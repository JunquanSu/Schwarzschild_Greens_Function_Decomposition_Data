# Lean proofs for Schwarzschild Green function decomposition

This branch provides rigorous Lean proofs for the Schwarzschild Green function
decomposition. The proofs establish that the integrals over the integrals over the large arcs vanish and that the
convergence times for the **direct part**, **QNM sum**, and **tail** agree with
the contour decomposition in the paper, within the scope stated below.

The [main branch](https://github.com/JunquanSu/Schwarzschild_Greens_Function_Decomposition_Data/tree/main)
is the data repository for
[*Decomposition of Schwarzschild Green’s Function*](https://arxiv.org/abs/2601.22015).
This proof branch has its own root commit and contains only the PDF, Lean
sources, and the files needed to build and check them.

Read the [illustrated PDF](paper/RWZ_Green_Function_Convergence.pdf).
**AI-generated. Do not use directly for publication.** LaTeX sources are not
included in this public branch.

## Scope and main results

The proofs cover the gravitational Regge–Wheeler and Zerilli equations,
each fixed integer multipole ell >= 2, finite nonzero source and observer
tortoise coordinates, and all six strict spatial orderings. Put
`d = |x - x'|` and `b = |x| + |x'|`, with time and tortoise coordinates in
the same units.

- For the full Green function, the integral over the upper large arc vanishes
  for `t < d`; the lower integral vanishes for `t > b`, along the specified
  common radius sequence.
- The direct part and reflected part have their own proved conditions for
  these arc integrals to vanish. The same-side interval `d < t < b` admits the mixed contours
  in the PDF. Opposite-side points have `d = b` and no such interval.
- For two points on the right, the direct part's PIA integral converges at
  high frequency for `t < x + x'`. Its direct NIA integral converges at high
  frequency for `t > -(x + x')`. Frequency zero is treated by one common
  cutoff; the separate divergent pieces are not assigned finite integrals.
- For two points on the left, the lower and upper horizon-mode sums converge
  absolutely for `t > x + x'` and `t < -(x + x')`, respectively. The zero-
  frequency contact term is retained.
- The specified paired QNM sum and full NIA tail converge absolutely for
  `t > b`. Their ordinary convergence fails for `t < b`, with the summation
  and contour prescriptions stated in the PDF.
- The causal, mixed-contour and late-time decompositions give the same
  retarded Green function. Frequency zero and algebraically special
  frequencies remain part of the proof.

The time-boundary equalities `t = d` and `t = b` are excluded. These statements
do not assert a result uniform in ell, an observer at null infinity, a Kerr
extension, or an all-order physical interpretation of formal WKB coefficients.
The source sign and all frequency conventions are specified in the PDF and
in the [Lean guide](lean/README.md).

## Files and verification

```text
paper/
  RWZ_Green_Function_Convergence.pdf   Watermarked article
lean/
  README.md                          Setup, conventions and theorem map
  lean-toolchain                     Lean 4.19.0
  lakefile.toml, lake-manifest.json   Pinned public dependencies
  RWZ.lean, RWZ/                     Exact accepted proof sources
  Check.lean                         Recursive axiom audit
  check.py                           Portable source build and hash check
  SOURCE_SHA256.json                 Accepted source hashes
```

Follow the [build instructions](lean/README.md). Python only runs the Lean
compiler and checks file hashes; Lean checks the proofs. The recursive audit
covers 13,418 RWZ theorem declarations, including generated auxiliary
declarations. Only `propext`, `Classical.choice`, and `Quot.sound` are allowed.
No `sorry` or additional mathematical axiom is accepted.
