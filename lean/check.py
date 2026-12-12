#!/usr/bin/env python3
"""Build the public proof sources and audit recursive axioms, using Lean itself.

Run with `lake env python3 check.py`. Python only schedules Lean; it does not
supply proof terms or decide mathematical statements. No third-party Python
packages are required. Successful modules can be reused on later runs.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import argparse, hashlib, json, os, re, subprocess, sys, time

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--jobs', type=int, default=2)
p.add_argument('--module', help='Build one module and its dependencies; omit for the full audit.')
p.add_argument('--hashes-only', action='store_true')
a = p.parse_args()
if a.jobs < 1:
    p.error('--jobs must be positive')
manifest = json.loads((ROOT / 'SOURCE_SHA256.json').read_text(encoding='utf-8'))['proof_sources']
for name, digest in manifest.items():
    if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest:
        sys.exit('FAIL: changed accepted proof source: ' + name)
print(f'PASS: {len(manifest)} accepted source hashes', flush=True)
if a.hashes_only:
    sys.exit(0)
version = subprocess.check_output(['lean', '--version'], text=True).strip()
if 'version 4.19.0' not in version:
    sys.exit('FAIL: use the pinned Lean 4.19.0 toolchain: ' + version)
modules = {name[:-5].replace('/', '.'): name for name in manifest}
deps = {}
for mod, name in modules.items():
    found = set()
    for line in (ROOT / name).read_text(encoding='utf-8').splitlines():
        if line.startswith('import '):
            for token in line.split('--', 1)[0][7:].split():
                if token == 'RWZ' or token.startswith('RWZ.'):
                    if token not in modules:
                        sys.exit('FAIL: missing project import ' + token)
                    found.add(token)
    deps[mod] = found
needed = set()
def visit(mod):
    if mod in needed:
        return
    if mod not in modules:
        sys.exit('FAIL: unknown module ' + mod)
    needed.add(mod)
    for dep in deps[mod]:
        visit(dep)
visit(a.module or 'RWZ')
base = ROOT / '.lake' / 'build' / 'lib' / 'lean'
logs = ROOT / 'logs'
logs.mkdir(exist_ok=True)
for m in needed:
    (base / (m.replace('.', '/') + '.olean')).parent.mkdir(parents=True, exist_ok=True)
stamp_path = logs / 'build_state.json'
state = json.loads(stamp_path.read_text(encoding='utf-8')) if stamp_path.exists() else {}
fingerprints = {}
def fingerprint(m):
    if m not in fingerprints:
        payload = version + manifest[modules[m]] + ''.join(fingerprint(d) for d in sorted(deps[m]))
        fingerprints[m] = hashlib.sha256(payload.encode()).hexdigest()
    return fingerprints[m]
for m in needed:
    fingerprint(m)
start = time.monotonic()
done = set()
pending = set(needed)
futures = {}
def compile_one(m):
    dest = base / (m.replace('.', '/') + '.olean')
    if state.get(m) == fingerprints[m] and dest.exists():
        return m, 0.0, True
    log = logs / (m.replace('.', '_') + '.log')
    t = time.monotonic()
    env = dict(os.environ, LEAN_NUM_THREADS='1')
    with log.open('w') as stream:
        r = subprocess.run(['lean', '-o', str(dest), modules[m]], stdout=stream, stderr=subprocess.STDOUT, env=env)
    if r.returncode:
        raise RuntimeError(f'FAIL: {m}; see {log.relative_to(ROOT)}\n{log.read_text(encoding='utf-8')[-6000:]}')
    return m, time.monotonic() - t, False
with ThreadPoolExecutor(max_workers=a.jobs) as pool:
    while pending or futures:
        ready = sorted(m for m in pending if deps[m] <= done)
        for m in ready[:max(0, a.jobs - len(futures))]:
            pending.remove(m)
            futures[pool.submit(compile_one, m)] = m
        if not futures:
            sys.exit('FAIL: project import cycle')
        finished, _ = wait(futures, return_when=FIRST_COMPLETED)
        for future in finished:
            m = futures.pop(future)
            try:
                _, seconds, cached = future.result()
            except Exception as e:
                print(e, file=sys.stderr)
                for f in futures:
                    f.cancel()
                sys.exit(1)
            done.add(m)
            if not cached:
                state[m] = fingerprints[m]
                temporary = stamp_path.with_suffix('.tmp')
                temporary.write_text(json.dumps(state, sort_keys=True), encoding='utf-8')
                temporary.replace(stamp_path)
            if len(done) % 50 == 0 or not cached:
                print(f'BUILD {len(done)}/{len(needed)} {m} {seconds:.3f}s' + (' cached' if cached else ''), flush=True)
if a.module:
    print(f'PARTIAL BUILD: {a.module}, {len(done)} modules; {time.monotonic()-start:.3f}s', flush=True)
    sys.exit(0)
if len(done) != len(manifest):
    sys.exit('FAIL: accepted sources outside the root import closure')
print('Running the Lean recursive axiom audit...', flush=True)
r = subprocess.run(['lean', 'Check.lean'], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
(logs / 'axiom_audit.log').write_text(r.stdout)
print(r.stdout, end='')
if r.returncode or 'PASS: 13418 RWZ theorem declarations' not in r.stdout:
    sys.exit('FAIL: recursive axiom audit')
receipt = {'source_modules': len(done), 'theorem_declarations': 13418,
           'lean': version, 'seconds': time.monotonic()-start,
           'axioms': ['propext', 'Classical.choice', 'Quot.sound'],
           'proof_sources_changed': False, 'success': True}
(logs / 'verification.json').write_text(json.dumps(receipt, indent=2)+'\n')
print('PASS: complete public proof build and recursive axiom audit', flush=True)
