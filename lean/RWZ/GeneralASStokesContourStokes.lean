import RWZ.GeneralASStokesContourCircleMatch
import RWZ.GeneralASStokesContourPrimitiveLimits

namespace RWZ
open Set Filter
open scoped Topology

/-- ACTUAL all-integer-ell physical Stokes contour identity. Both banks,
actual far endpoint, finite descent, nonperiodic inverse paths and vanishing
closing arc have been proved. No residue/contour/derivative conclusion is
an argument to this theorem. Residue evaluation is a separate consumer. -/
theorem gasc_actual_stokes_circle (ell:ℕ) (hell:2≤ell) :
    Complex.I*(gascQPrime ell:ℂ)=(∮ z in C((0:ℂ),2),gascDensity ell z) := by
  have hh := (gasc_actual_primitive_limit ell hell (Or.inl rfl)).sub
    (gasc_actual_primitive_limit ell hell (Or.inr rfl))
  rw [gasc_actual_q_primitive ell hell] at hh
  exact tendsto_nhds_unique hh (gasc_actual_radial_difference_limit ell hell)

theorem gasc_actual_q_derivative (ell:ℕ) (hell:2≤ell) :
    deriv (niaStrengthReal .axial ell) (gascGamma ell)=gascQPrime ell :=
  (gasc_q_derivative ell hell).deriv

end RWZ
