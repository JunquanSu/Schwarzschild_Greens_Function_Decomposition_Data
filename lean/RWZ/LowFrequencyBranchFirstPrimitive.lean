import RWZ.LowFrequencyAmplitudeVertical
import Mathlib.Algebra.GeomSum

namespace RWZ.LowFrequencyBranchFirst
open Set Filter MeasureTheory intervalIntegral
open scoped Topology

/-- Radial primitive for the SAME frequency-zero comparison kernel.
The principal logarithm is evaluated on the actual exterior sheet. -/
noncomputable def radialPrimitive (n : ℕ) (r : ℂ) : ℂ :=
  (∑ j ∈ Finset.range (n+1), r^(j+1)/((j+1:ℕ):ℂ)) + Complex.log (r-1)

theorem radial_primitive_derivative (n : ℕ) {r : ℂ}
    (hr : r-1 ∈ Complex.slitPlane) :
    HasDerivAt (radialPrimitive n) (r^(n+1)/(r-1)) r := by
  have hpoly : HasDerivAt
      (fun z : ℂ => ∑ j ∈ Finset.range (n+1), z^(j+1)/((j+1:ℕ):ℂ))
      (∑ j ∈ Finset.range (n+1), r^j) r := by
    convert HasDerivAt.sum (u := Finset.range (n+1)) (fun j _ =>
      ((hasDerivAt_id r).pow (j+1)).div_const ((j+1:ℕ):ℂ)) using 1
    apply Finset.sum_congr rfl
    intro j _
    have hj : ((j+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j)
    push_cast at hj
    simp only [Nat.add_sub_cancel, mul_one]
    field_simp
  have hlog := (Complex.hasDerivAt_log hr).comp r ((hasDerivAt_id r).sub_const 1)
  apply (hpoly.add hlog).congr_deriv
  have hn := Complex.slitPlane_ne_zero hr
  have hg := geom_sum_mul r (n+1)
  simp only [mul_one]
  field_simp
  linear_combination hg

/-- The primitive is composed with the proved exterior inverse, rather
than with a root selected only by an exponential equation. -/
theorem actual_primitive_spatial_derivative (ell : ℕ) {Z : ℂ}
    (hZ : Z ∈ exteriorAnalyticDomain) :
    HasDerivAt (fun Y => radialPrimitive (2*ell) (exteriorAnalyticRho Y))
      ((exteriorAnalyticRho Z)^(2*ell)) Z := by
  have hi := exterior_analytic_inverse Z hZ
  have hr := exterior_slit_rho_ne_zero hi.1
  have h1 := Complex.slitPlane_ne_zero hi.1
  apply ((radial_primitive_derivative (2*ell) hi.1).comp Z
    (low_frequency_amplitude_sheet_rho_derivative Z hZ)).congr_deriv
  dsimp [lowFrequencyAmplitudeF]
  rw [pow_succ]
  field_simp

end RWZ.LowFrequencyBranchFirst
