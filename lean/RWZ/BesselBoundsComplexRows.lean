import RWZ.BesselBoundsComplexError

/-! Cauchy control of the actual derivative remainder. No differentiation
of an uncontrolled pointwise O term is used: the error is a holomorphic
function with an explicit bound on each entire boundary circle. -/
namespace RWZ
open Complex Filter Set Metric
open scoped Topology

theorem bessel_bounds_imaginary_disk {z w : ℂ} (hz : 0 < |z.im|)
    (hw : dist w z ≤ |z.im| / 2) :
    w ∈ Complex.slitPlane ∧ |z.im| / 2 ≤ ‖w‖ := by
  have h1 := abs_sub_abs_le_abs_sub z.im w.im
  have h2 := Complex.abs_im_le_norm (z - w)
  simp only [Complex.sub_im] at h2
  have h3 : |z.im| - |w.im| ≤ dist w z := by
    rw [dist_eq_norm, norm_sub_rev]
    exact h1.trans h2
  have hwi : |z.im| / 2 ≤ |w.im| := by linarith
  constructor
  · right
    intro hzero
    rw [hzero, abs_zero] at hwi
    linarith
  · exact hwi.trans (Complex.abs_im_le_norm w)

theorem bessel_bounds_scaled_K_hasDerivAt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt besselBoundsScaledK
      (Complex.exp z * (besselK1CanonicalState z + deriv besselK1CanonicalState z)) z := by
  have hK : HasDerivAt besselK1CanonicalState (deriv besselK1CanonicalState z) z :=
    (bessel_bounds_state_analytic true z hz).differentiableAt.hasDerivAt
  convert (Complex.hasDerivAt_exp z).mul hK using 1
  dsimp [besselBoundsScaledK]
  ring

/-- Actual scaled first-row remainder controls the derivative by Cauchy. -/
theorem bessel_bounds_complex_scaled_sum_error {z : ℂ} (hz : 0 < |z.im|) :
    ‖Complex.exp z * (besselK1CanonicalState z + deriv besselK1CanonicalState z)‖ ≤
      12 / |z.im| ^ 2 := by
  have hr : 0 < |z.im| / 2 := half_pos hz
  have hslit : z ∈ Complex.slitPlane :=
    (bessel_bounds_imaginary_disk hz (by simp; positivity)).1
  let f : ℂ → ℂ := fun w => besselBoundsScaledK w - besselSecondUnitConstant
  have hA : AnalyticOnNhd ℂ f Complex.slitPlane :=
    bessel_bounds_scaled_K_analytic.sub (analyticOnNhd_const)
  have hD := hA.differentiableOn
  have hball : closedBall z (|z.im| / 2) ⊆ Complex.slitPlane := by
    intro w hw
    exact (bessel_bounds_imaginary_disk hz hw).1
  have hbound := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hD.diffContOnCl_ball hball) (C := 3 / (|z.im| / 2)) (by
      intro w hw
      have hgeo := bessel_bounds_imaginary_disk hz (sphere_subset_closedBall hw)
      exact (bessel_bounds_complex_scaled_value_error hgeo.1).trans
        (div_le_div_of_nonneg_left (by norm_num) hr hgeo.2))
  have hderiv := (bessel_bounds_scaled_K_hasDerivAt hslit).sub_const besselSecondUnitConstant
  rw [hderiv.deriv] at hbound
  convert hbound using 1
  field_simp
  ring

/-- Explicit error in the actual derivative row, on both imaginary half-planes. -/
theorem bessel_bounds_complex_scaled_deriv_error {z : ℂ} (hz : 0 < |z.im|) :
    ‖Complex.exp z * deriv besselK1CanonicalState z + besselSecondUnitConstant‖ ≤
      12 / |z.im| ^ 2 + 3 / ‖z‖ := by
  have hslit : z ∈ Complex.slitPlane :=
    (bessel_bounds_imaginary_disk hz (by simp; positivity)).1
  calc
    _ = ‖Complex.exp z * (besselK1CanonicalState z + deriv besselK1CanonicalState z) -
        (Complex.exp z * besselK1CanonicalState z - besselSecondUnitConstant)‖ := by congr 1; ring
    _ ≤ ‖Complex.exp z * (besselK1CanonicalState z + deriv besselK1CanonicalState z)‖ +
        ‖Complex.exp z * besselK1CanonicalState z - besselSecondUnitConstant‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add (bessel_bounds_complex_scaled_sum_error hz)
      (bessel_bounds_complex_scaled_value_error hslit)

/-- Actual physical unit basis, with explicit complex errors in both rows. -/
theorem bessel_bounds_complex_unit_rows_error {z : ℂ} (hz : 0 < |z.im|) :
    ‖Complex.exp z * besselK1UnitRecessiveState z - 1‖ ≤
        ‖besselSecondUnitConstant⁻¹‖ * (3 / ‖z‖) ∧
      ‖Complex.exp z * deriv besselK1UnitRecessiveState z + 1‖ ≤
        ‖besselSecondUnitConstant⁻¹‖ * (12 / |z.im| ^ 2 + 3 / ‖z‖) := by
  have hslit : z ∈ Complex.slitPlane :=
    (bessel_bounds_imaginary_disk hz (by simp; positivity)).1
  have hc := inv_mul_cancel₀ bessel_second_unit_constant_ne_zero
  have heq : Complex.exp z * besselK1UnitRecessiveState z - 1 =
      besselSecondUnitConstant⁻¹ * (Complex.exp z * besselK1CanonicalState z - besselSecondUnitConstant) := by
    unfold besselK1UnitRecessiveState
    rw [mul_sub, hc]
    ring
  have heq' : Complex.exp z * deriv besselK1UnitRecessiveState z + 1 =
      besselSecondUnitConstant⁻¹ * (Complex.exp z * deriv besselK1CanonicalState z + besselSecondUnitConstant) := by
    rw [bessel_K1_unit_recessive_deriv hslit, mul_add, hc]
    ring
  rw [heq, heq', norm_mul, norm_mul]
  exact ⟨mul_le_mul_of_nonneg_left (bessel_bounds_complex_scaled_value_error hslit) (norm_nonneg _),
    mul_le_mul_of_nonneg_left (bessel_bounds_complex_scaled_deriv_error hz) (norm_nonneg _)⟩

#print axioms bessel_bounds_complex_scaled_sum_error
#print axioms bessel_bounds_complex_unit_rows_error

end RWZ
