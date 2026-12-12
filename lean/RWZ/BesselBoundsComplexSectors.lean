import RWZ.BesselBoundsComplexLimits

/-! Actual derivative remainders on closed sectors separated from the
negative cut. The sector is specified geometrically; it is not an assumed
asymptotic bound. Cauchy circles are proved to stay inside the slit. -/
namespace RWZ
open Complex Filter Set Metric
open scoped Topology

theorem bessel_bounds_disk_norm {z w : ℂ} (hw : dist w z ≤ ‖z‖ / 2) :
    ‖z‖ / 2 ≤ ‖w‖ := by
  have h := norm_sub_norm_le z w
  have hd : ‖z - w‖ ≤ ‖z‖ / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hw
  linarith

/-- For Re z>=0 the norm-radius disk stays away from the negative cut. -/
theorem bessel_bounds_right_disk {z w : ℂ} (hz : z ≠ 0) (hr : 0 ≤ z.re)
    (hw : dist w z ≤ ‖z‖ / 2) : w ∈ Complex.slitPlane := by
  by_cases him : w.im = 0
  · by_cases hre : 0 < w.re
    · exact Or.inl hre
    · have hre' : w.re ≤ 0 := le_of_not_gt hre
      have hmul : z.re * w.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr hre'
      have hd : ‖z - w‖ ≤ ‖z‖ / 2 := by simpa [dist_eq_norm, norm_sub_rev] using hw
      have hsz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      have hsd : ‖z - w‖ ^ 2 = (z.re - w.re) ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, him, sub_zero]
        ring
      have hn := norm_pos_iff.mpr hz
      have hd0 := norm_nonneg (z - w)
      nlinarith [sq_nonneg w.re]
  · exact Or.inr him

/-- Actual scaled derivative remainder throughout the right half-plane. -/
theorem bessel_bounds_complex_right_sum_error {z : ℂ} (hz : z ≠ 0) (hr : 0 ≤ z.re) :
    ‖Complex.exp z * (besselK1CanonicalState z + deriv besselK1CanonicalState z)‖ ≤ 12 / ‖z‖ ^ 2 := by
  have hn := norm_pos_iff.mpr hz
  have hR : 0 < ‖z‖ / 2 := half_pos hn
  have hs := bessel_bounds_right_disk hz hr (show dist z z ≤ ‖z‖ / 2 by simp; positivity)
  let f : ℂ → ℂ := fun w => besselBoundsScaledK w - besselSecondUnitConstant
  have hA : AnalyticOnNhd ℂ f Complex.slitPlane :=
    bessel_bounds_scaled_K_analytic.sub analyticOnNhd_const
  have hball : closedBall z (‖z‖ / 2) ⊆ Complex.slitPlane := by
    intro w hw
    exact bessel_bounds_right_disk hz hr hw
  have hbound := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
    (hA.differentiableOn.diffContOnCl_ball hball) (C := 3 / (‖z‖ / 2)) (by
      intro w hw
      have hw' := sphere_subset_closedBall hw
      exact (bessel_bounds_complex_scaled_value_error (bessel_bounds_right_disk hz hr hw')).trans
        (div_le_div_of_nonneg_left (by norm_num) hR (bessel_bounds_disk_norm hw')))
  rw [((bessel_bounds_scaled_K_hasDerivAt hs).sub_const besselSecondUnitConstant).deriv] at hbound
  convert hbound using 1
  field_simp
  ring

/-- Sharper imaginary disk estimate: the original center norm is retained. -/
theorem bessel_bounds_complex_imaginary_sum_error {z : ℂ} (hz : 0 < |z.im|) :
    ‖Complex.exp z * (besselK1CanonicalState z + deriv besselK1CanonicalState z)‖ ≤
      12 / (‖z‖ * |z.im|) := by
  have hn : 0 < ‖z‖ := lt_of_lt_of_le hz (Complex.abs_im_le_norm z)
  have hR : 0 < |z.im| / 2 := half_pos hz
  have hs := (bessel_bounds_imaginary_disk hz (show dist z z ≤ |z.im| / 2 by simp; positivity)).1
  let f : ℂ → ℂ := fun w => besselBoundsScaledK w - besselSecondUnitConstant
  have hA : AnalyticOnNhd ℂ f Complex.slitPlane :=
    bessel_bounds_scaled_K_analytic.sub analyticOnNhd_const
  have hball : closedBall z (|z.im| / 2) ⊆ Complex.slitPlane := by
    intro w hw
    exact (bessel_bounds_imaginary_disk hz hw).1
  have hbound := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
    (hA.differentiableOn.diffContOnCl_ball hball) (C := 3 / (‖z‖ / 2)) (by
      intro w hw
      have hw' := sphere_subset_closedBall hw
      have hd : dist w z ≤ ‖z‖ / 2 := hw'.trans (by linarith [Complex.abs_im_le_norm z])
      exact (bessel_bounds_complex_scaled_value_error (bessel_bounds_imaginary_disk hz hw').1).trans
        (div_le_div_of_nonneg_left (by norm_num) (half_pos hn) (bessel_bounds_disk_norm hd)))
  rw [((bessel_bounds_scaled_K_hasDerivAt hs).sub_const besselSecondUnitConstant).deriv] at hbound
  convert hbound using 1
  field_simp
  ring

/-- This geometric union covers every fixed closed angular sector away from
the negative cut after a suitable fixed 0<eta<=1 is selected. -/
theorem bessel_bounds_complex_sector_sum_error {z : ℂ} {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hz : z ≠ 0)
    (hsector : 0 ≤ z.re ∨ η * ‖z‖ ≤ |z.im|) :
    ‖Complex.exp z * (besselK1CanonicalState z + deriv besselK1CanonicalState z)‖ ≤
      12 / (η * ‖z‖ ^ 2) := by
  have hn := norm_pos_iff.mpr hz
  rcases hsector with hr | hi
  · apply (bessel_bounds_complex_right_sum_error hz hr).trans
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith [sq_nonneg ‖z‖]
  · have him : 0 < |z.im| := lt_of_lt_of_le (mul_pos hη hn) hi
    apply (bessel_bounds_complex_imaginary_sum_error him).trans
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith

theorem bessel_bounds_complex_sector_unit_rows_error {z : ℂ} {η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hz : z ∈ Complex.slitPlane)
    (hsector : 0 ≤ z.re ∨ η * ‖z‖ ≤ |z.im|) :
    ‖Complex.exp z * besselK1UnitRecessiveState z - 1‖ ≤ ‖besselSecondUnitConstant⁻¹‖ * (3 / ‖z‖) ∧
    ‖Complex.exp z * deriv besselK1UnitRecessiveState z + 1‖ ≤
      ‖besselSecondUnitConstant⁻¹‖ * (12 / (η * ‖z‖ ^ 2) + 3 / ‖z‖) := by
  have hc := inv_mul_cancel₀ bessel_second_unit_constant_ne_zero
  have hV := bessel_bounds_complex_scaled_value_error hz
  have hsum := bessel_bounds_complex_sector_sum_error hη hη1 (Complex.slitPlane_ne_zero hz) hsector
  have hD : ‖Complex.exp z * deriv besselK1CanonicalState z + besselSecondUnitConstant‖ ≤
      12 / (η * ‖z‖ ^ 2) + 3 / ‖z‖ := by
    calc
      _ = ‖Complex.exp z * (besselK1CanonicalState z + deriv besselK1CanonicalState z) -
          (Complex.exp z * besselK1CanonicalState z - besselSecondUnitConstant)‖ := by congr 1; ring
      _ ≤ ‖Complex.exp z * (besselK1CanonicalState z + deriv besselK1CanonicalState z)‖ +
          ‖Complex.exp z * besselK1CanonicalState z - besselSecondUnitConstant‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add hsum hV
  have heq : Complex.exp z * besselK1UnitRecessiveState z - 1 =
      besselSecondUnitConstant⁻¹ * (Complex.exp z * besselK1CanonicalState z - besselSecondUnitConstant) := by
    unfold besselK1UnitRecessiveState
    rw [mul_sub, hc]
    ring
  have heq' : Complex.exp z * deriv besselK1UnitRecessiveState z + 1 =
      besselSecondUnitConstant⁻¹ * (Complex.exp z * deriv besselK1CanonicalState z + besselSecondUnitConstant) := by
    rw [bessel_K1_unit_recessive_deriv hz, mul_add, hc]
    ring
  rw [heq, heq', norm_mul, norm_mul]
  exact ⟨mul_le_mul_of_nonneg_left hV (norm_nonneg _), mul_le_mul_of_nonneg_left hD (norm_nonneg _)⟩

#print axioms bessel_bounds_complex_sector_unit_rows_error

end RWZ
