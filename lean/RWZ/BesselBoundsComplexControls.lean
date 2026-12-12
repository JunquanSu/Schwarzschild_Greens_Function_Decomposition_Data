import RWZ.BesselBoundsComplexSectors

/-! Predeclared known radicands and hostile wrong-sign/normalization controls.
These are exact kernel controls; the main author's independent numerical
Notebook is not loaded into the proofs. -/
namespace RWZ
open Complex Filter Set Metric
open scoped Topology

theorem bessel_bounds_complex_control_known_radicands :
    besselBoundsRadicand 1 1 = 3 ∧ besselBoundsRadicand Complex.I 1 = 2 - Complex.I := by
  norm_num [besselBoundsRadicand, Complex.inv_I, div_eq_mul_inv, sub_eq_add_neg]

/-- The wrong radicand sign actually crosses the cut, even at positive z. -/
theorem bessel_bounds_complex_control_rejects_radicand_sign :
    ¬ (2 * (3 : ℂ) - (3 : ℂ) ^ 2 / 1 ∈ Complex.slitPlane) := by
  norm_num [Complex.mem_slitPlane_iff]

/-- The actual canonical root at the exact known input has square3. -/
theorem bessel_bounds_complex_control_known_root :
    besselSecondSqrt (besselBoundsRadicand 1 1) ^ 2 = 3 := by
  rw [bessel_bounds_complex_control_known_radicands.1]
  exact bessel_second_sqrt_sq (Or.inl (by norm_num))

/-- Replacing the actual unit value limit by -1 is rejected on each ray. -/
theorem bessel_bounds_complex_control_rejects_unit_value_sign (upper : Bool) :
    ¬ Tendsto (fun y : ℝ => Complex.exp (besselBoundsDirection upper * (y : ℂ)) *
      besselK1UnitRecessiveState (besselBoundsDirection upper * (y : ℂ))) atTop (𝓝 (-1)) := by
  intro h
  have heq := tendsto_nhds_unique (bessel_bounds_complex_unit_ray_limits upper).1 h
  norm_num at heq

/-- Replacing the actual unit derivative limit by +1 is likewise rejected. -/
theorem bessel_bounds_complex_control_rejects_unit_deriv_sign (upper : Bool) :
    ¬ Tendsto (fun y : ℝ => Complex.exp (besselBoundsDirection upper * (y : ℂ)) *
      deriv besselK1UnitRecessiveState (besselBoundsDirection upper * (y : ℂ))) atTop (𝓝 1) := by
  intro h
  have heq := tendsto_nhds_unique (bessel_bounds_complex_unit_ray_limits upper).2 h
  norm_num at heq

/-- An overlarge Cauchy circle meets the cut: this is an actual domain defect. -/
theorem bessel_bounds_complex_control_rejects_overlarge_disk :
    ¬ closedBall (1 : ℂ) 2 ⊆ Complex.slitPlane := by
  intro h
  have hmem : (-1 : ℂ) ∈ closedBall (1 : ℂ) 2 := by
    norm_num [Metric.mem_closedBall, dist_eq_norm]
  have := h hmem
  norm_num [Complex.mem_slitPlane_iff] at this

#print axioms bessel_bounds_complex_sector_unit_rows_error
#print axioms bessel_bounds_complex_unit_uniform
#print axioms bessel_bounds_complex_control_rejects_overlarge_disk
#print axioms bessel_bounds_complex_integral_analytic
#print axioms bessel_bounds_complex_integral_identity
#print axioms bessel_bounds_complex_scaled_value_error
#print axioms bessel_bounds_complex_scaled_sum_error
#print axioms bessel_bounds_complex_scaled_deriv_error
#print axioms bessel_bounds_complex_unit_limits
#print axioms bessel_bounds_complex_control_rejects_radicand_sign
#print axioms bessel_bounds_complex_control_rejects_unit_value_sign
#print axioms bessel_bounds_complex_control_rejects_unit_deriv_sign

end RWZ
