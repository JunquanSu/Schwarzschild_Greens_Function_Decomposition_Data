# Schwarzschild Green function decomposition

This is the data repository for
[*Decomposition of Schwarzschild Green’s Function*](https://arxiv.org/abs/2601.22015).
The [main branch](https://github.com/JunquanSu/Schwarzschild_Greens_Function_Decomposition_Data/tree/main)
contains the data used to make the plots in the paper.

The [Lean proof branch](https://github.com/JunquanSu/Schwarzschild_Greens_Function_Decomposition_Data/tree/codex/lean-formalization)
provides rigorous Lean proofs for Schwarzschild Green function decomposition,
with an illustrated PDF and runnable code. The proofs establish that the
integrals over the large arcs vanish and that the convergence times for the **direct part**,
**QNM sum**, and **tail** agree with the contour decomposition in the paper.
They cover the gravitational Regge–Wheeler and Zerilli equations for each
fixed ell >= 2 and finite source and observer positions, under the precise
conditions stated in the PDF. The time-boundary equalities are excluded.

The PDF is marked **“AI-generated. Do not use directly for publication.”**
The proof branch contains only this PDF, the Lean sources, and the files
needed to build and check them. LaTeX sources are not public.
