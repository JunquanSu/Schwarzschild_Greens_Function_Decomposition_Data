import RWZ.LowFrequencyBranchFirstSpatialFarODE

namespace RWZ.LowFrequencyBranchFirst.SpatialFar
open Set Filter
open scoped Topology NNReal ENNReal

noncomputable def radialValue (ell : ℕ) (r : ℂ) : ℂ :=
  profile ell r⁻¹/r^ell

noncomputable def radialFirst (ell : ℕ) (r : ℂ) : ℂ :=
  -((ell:ℂ)*profile ell r⁻¹+r⁻¹*deriv (profile ell) r⁻¹)/r^(ell+1)

noncomputable def radialSecond (ell : ℕ) (r : ℂ) : ℂ :=
  ((ell:ℂ)*((ell:ℂ)+1)*profile ell r⁻¹+
    2*((ell:ℂ)+1)*r⁻¹*deriv (profile ell) r⁻¹+
      (r⁻¹)^2*deriv (deriv (profile ell)) r⁻¹)/r^(ell+2)

theorem actual_radial_value_derivative (ell : ℕ) (hell : 2 ≤ ell) {r : ℂ}
    (hr : r ≠ 0) (hz : ‖r⁻¹‖ < 1/growth ell) :
    HasDerivAt (radialValue ell) (radialFirst ell r) r := by
  have hm : r⁻¹ ∈ Metric.ball (0:ℂ) (seriesRadius ell) := by
    simpa only [Metric.mem_ball,dist_zero_right] using hz
  have hH := (actual_profile_analytic ell hell _ hm).differentiableAt.hasDerivAt
  have hd := (hH.comp r (hasDerivAt_inv hr)).div ((hasDerivAt_id r).pow ell) (pow_ne_zero _ hr)
  convert hd using 1
  dsimp [radialValue,radialFirst]
  have hp : r^ell=r^(ell-1)*r := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ ell)]
  field_simp [hr]
  simp only [pow_add,pow_succ,hp]
  ring

theorem actual_radial_first_derivative (ell : ℕ) (hell : 2 ≤ ell) {r : ℂ}
    (hr : r ≠ 0) (hz : ‖r⁻¹‖ < 1/growth ell) :
    HasDerivAt (radialFirst ell) (radialSecond ell r) r := by
  have hm : r⁻¹ ∈ Metric.ball (0:ℂ) (seriesRadius ell) := by
    simpa only [Metric.mem_ball,dist_zero_right] using hz
  have hH := (actual_profile_analytic ell hell _ hm).differentiableAt.hasDerivAt
  have hH1 := ((actual_profile_analytic ell hell).deriv _ hm).differentiableAt.hasDerivAt
  have hi := hasDerivAt_inv hr
  have hd := (((hH.comp r hi).const_mul (ell:ℂ)).add
    (hi.mul (hH1.comp r hi))).neg.div ((hasDerivAt_id r).pow (ell+1)) (pow_ne_zero _ hr)
  convert hd using 1
  dsimp [radialFirst,radialSecond]
  push_cast
  generalize profile ell r⁻¹ = H0
  generalize deriv (profile ell) r⁻¹ = H1
  generalize deriv (deriv (profile ell)) r⁻¹ = H2
  simp only [pow_succ,pow_add]
  field_simp [hr]
  ring_nf
  simp only [inv_pow]
  field_simp [hr]
  ring

/-- The constructed convergent infinity series solves the ACTUAL radial
zero-RW equation, retaining the -3/r^3 spin term. -/
theorem actual_radial_zero_ode (ell : ℕ) (hell : 2 ≤ ell) {r : ℂ}
    (_hr : r ≠ 0) (hz : ‖r⁻¹‖ < 1/growth ell) :
    (1-r⁻¹)*radialSecond ell r+radialFirst ell r/r^2-
      (((ell:ℂ)*((ell:ℂ)+1))/r^2-3/r^3)*radialValue ell r=0 := by
  have hm : r⁻¹ ∈ EMetric.ball (0:ℂ) (seriesRadius ell:ℝ≥0∞) := by
    rw [Metric.emetric_ball_nnreal,Metric.mem_ball,dist_zero_right]
    exact hz
  have he := normalized_static_operator ell r⁻¹ (profile ell r⁻¹)
    (deriv (profile ell) r⁻¹) (deriv (deriv (profile ell)) r⁻¹)
  rw [actual_profile_ode ell hell hm,mul_zero] at he
  dsimp [radialValue,radialFirst,radialSecond]
  have hh := congrArg (fun w : ℂ => w/r^(ell+2)) he
  convert hh using 1
  · simp only [pow_succ,pow_add,div_eq_mul_inv,mul_inv_rev,←inv_pow]
    ring
  · simp

end RWZ.LowFrequencyBranchFirst.SpatialFar
