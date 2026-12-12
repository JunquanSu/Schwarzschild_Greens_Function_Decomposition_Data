import RWZ.RegularizedIncidenceQuadrantError

/-! Actual regularized right-bank incidence backend.

`value` is defined from the actual one-sided right-bank limit, with
`value_eq_actual` on Re(k)>0 and `value_NIA_eq_hatA` on the high NIA,
including its resonant lattice. The raw assigned pole product is never
used as its analytic extension value.

Both parities: holomorphy, closed-quadrant exterior continuity, good-circle
upper bounds and actual positive-real-axis O(1/R) errors.

RW all integer ell>=2: actual NIA O(R^-1/2), bounded F and bounded model
error on the entire exterior fourth quadrant. The global bound uses
Locke's independent N1, actual common-circle two-row column bounds and
MAIN's bounded quarter-annulus geometry/maximum modulus. No physical
boundedness, holomorphy, matching error or nonzero-W conclusion is a
premise. Polar NIA matching/global bound and MAIN's harmonic O(R^-1/3)
error/inverse-W consumer remain separate downstream obligations.
-/
