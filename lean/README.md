# Build and read the Lean proofs

## Requirements

Use the toolchain in `lean-toolchain`: Lean 4.19.0, with Lake. An Elan
installation can select this version automatically. Python 3.9 or newer is
needed for the small build driver; no Python packages are required. Git and
network access are needed to fetch the pinned public dependencies.

From the repository root:

```sh
cd lean
lake exe cache get
lake env python3 check.py --jobs 2
```

The mathlib commit is pinned to
`c44e0c8ee63ca166450922a373c7409c5d26b00b` (v4.19.0); its dependencies are
also pinned in `lake-manifest.json`. Keep that lockfile: Lake uses it when
fetching missing dependencies. The downloaded cache is for external
dependencies only. Every project proof module is compiled from source.
`check.py` uses at most two Lean processes by default, prints progress, and
keeps successful modules for subsequent runs. The first run compiles all
2,178 project modules; later runs reuse unchanged modules. `logs/verification.json` and
`logs/axiom_audit.log` are generated locally. A failed hash, compile, theorem
count or axiom check exits with a nonzero status.

For a source-only integrity check:

```sh
python3 check.py --hashes-only
```

`lake build RWZ` is also a standard Lake build target. The Python driver
provides bounded concurrency and the final recursive axiom audit. Its
optional `--module RWZ.Potential` builds only that module's dependencies
and explicitly reports a partial build, not full verification.

## Conventions

The proofs use dimensionless coordinates
`X = x/(2M)`, `Y = x'/(2M)`, `T = t/(2M)`, `k = 2M omega`, and `s = -i k`.
The tortoise coordinate is `X = rho + log(rho - 1)`, where `rho = r/(2M)`.
`Parity` selects the physical Regge–Wheeler or Zerilli potential.

The radial operator is `d_X^2 - s^2 - Q`. Its Green function has source
`+delta(X-Y)`. With `W[f,g] = f g' - g f'`, the normalization is
`W = -2 s A_inc = 2 i k A_inc`. The corresponding time wave operator has
source `-delta(T) delta(X-Y)`, so the free response after the front is
`-1/2`. This overall source sign does not change the convergence times.
The right k bank maps to `Im(s) < 0`; residues obey `Res_k = i Res_s`.
The clockwise inverse contributes `-i` times a k-plane residue.

Set `d = |X-Y|`, `S = X+Y`, and `B = |X|+|Y|`. All final physical statements
assume ell >= 2 and fixed finite nonzero X and Y. The two time-front
equalities are excluded. Frequency zero and algebraically special
frequencies are included; the exceptional N=8 mode at ell=2 is not passed
through a generic simple-pole formula.

## Where to read the proofs

All module names below start with `RWZ.`. The source comments and theorem
types give the precise hypotheses and the contour or summation prescription.

| Subject | Main source |
| --- | --- |
| Complete strict-time decomposition | [StrictRetardedDecomposition](RWZ/StrictRetardedDecomposition.lean) |
| Full circular contour and QNM inverse | [SpectralContourCompletionFullCircleSpectral](RWZ/SpectralContourCompletionFullCircleSpectral.lean) |
| Full lower large arc, including its corner | [FullOuterCornerPhysical](RWZ/FullOuterCornerPhysical.lean) and [FullOuterCornerPath](RWZ/FullOuterCornerPath.lean) |
| Direct part PIA convergence | [PIAActualConvergence](RWZ/PIAActualConvergence.lean) |
| QNM convergence and earlier-time failure | [QNMPairedSurvivorActual](RWZ/QNMPairedSurvivorActual.lean) |
| Full NIA tail integral | [NIAGlobalLimits](RWZ/NIAGlobalLimits.lean) |
| Horizon-mode convergence | [HorizonPhysicalModesConvergence](RWZ/HorizonPhysicalModesConvergence.lean) |
| Right direct part and mixed circular contour | [RightOuterCircleGlobal](RWZ/RightOuterCircleGlobal.lean) |
| Left horizon-mode inverse | [SpectralContourCompletionLeftGlobal](RWZ/SpectralContourCompletionLeftGlobal.lean) |

The final theorem is
`RWZ.StrictRetardedDecomposition.actual_strict_time_decomposition`.
Its arguments are the potential parity, ell with ell >= 2, real T/X/Y,
nonzero X/Y, and the two excluded time equalities. It does not ask the
caller to supply the desired WKB matching, arc estimate or contour identity.
It refers in every time region to the same `RetardedInverseTime.timeKernel`.

## What the check establishes

`SOURCE_SHA256.json` identifies the exact 2,178 accepted project source
files. The prior complete research acceptance also included 341 native
checks, finite-contour controls, independent semantic reviews and saved
Mathematica derivations. Those research records and Notebooks are not part
of this deliberately small public release.

The public command recompiles the proof library and performs a recursive
Lean axiom audit over 13,418 RWZ theorem declarations, including their
private dependencies. Its only allowed axioms are `propext`,
`Classical.choice` and `Quot.sound`. This build does not rerun the separate
Mathematica or independent-review workflow, and is not described as doing so.

The hash of the prior final scoped acceptance receipt is
`33e86596f9063c6e40e15492887ffc53529c4af9bd06b5869c227822d5d59f41`.
Formal high-order WKB coefficients remain distinct from an all-order physical
connection formula. No equality-case, ell-uniform, null-infinity or Kerr
claim is added by this release.

## Release validation

On 12 December 2026, all 2,178 project modules were compiled from the accepted
source files in an isolated checkout, using the pinned public dependencies.
Only external dependency caches were reused. The recursive axiom audit
passed for all 13,418 RWZ theorem declarations. The source-hash check also
rejected a deliberately changed proof file.
