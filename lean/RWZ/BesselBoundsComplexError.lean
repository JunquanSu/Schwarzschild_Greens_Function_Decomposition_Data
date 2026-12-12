import RWZ.BesselBoundsComplexIdentity

/-! Actual whole-slit value remainder, extracted from the exact integral.
The constant3 is an explicit coarse bound, not an optimized asymptotic
coefficient. No fitting or unknown remainder estimate is a premise. -/
namespace RWZ
open Complex Filter MeasureTheory Set Metric
open scoped Topology

theorem bessel_bounds_sqrt_error_coarse {z : ℂ} (hz : z ∈ Complex.slitPlane)
    {u : ℝ} (hu : 0 < u) :
    ‖besselSecondSqrt (besselBoundsRadicand z u) - (Real.sqrt (2 * u) : ℂ)‖ ≤
      (u + u ^ 2) / ‖z‖ := by
  have ht : 0 < Real.sqrt (2 * u) := Real.sqrt_pos.2 (by positivity)
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ 2 * u)
  have hfrac : u ^ 2 / Real.sqrt (2 * u) ≤ u + u ^ 2 := by
    apply (div_le_iff₀ ht).2
    by_cases hsmall : u ≤ 1
    · have hs : u ≤ Real.sqrt (2 * u) := by nlinarith
      have hp := mul_le_mul_of_nonneg_left hs hu.le
      have hq : 0 ≤ u ^ 2 * Real.sqrt (2 * u) := by positivity
      nlinarith
    · have hs : 1 ≤ Real.sqrt (2 * u) := by nlinarith
      have hp := mul_le_mul_of_nonneg_left hs (sq_nonneg u)
      have hq : 0 ≤ u * Real.sqrt (2 * u) := by positivity
      nlinarith
  have hn := (norm_pos_iff.mpr (Complex.slitPlane_ne_zero hz)).le
  calc
    _ ≤ u ^ 2 / (‖z‖ * Real.sqrt (2 * u)) := bessel_bounds_complex_sqrt_error hz hu
    _ = (u ^ 2 / Real.sqrt (2 * u)) / ‖z‖ := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hfrac hn

theorem bessel_bounds_power_exp_integral (n : ℕ) :
    (∫ u : ℝ in Ioi 0, u ^ n * Real.exp (-u)) = (n.factorial : ℝ) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (n + 1 : ℕ)) (r := 1) (by positivity) (by norm_num)
  have hc : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  rw [hc, Real.Gamma_nat_eq_factorial] at h
  simpa only [one_div, inv_one, Real.one_rpow, mul_one, add_sub_cancel_right,
    Real.rpow_natCast, one_mul] using h

noncomputable def besselBoundsComplexErrorMajorant (z : ℂ) (u : ℝ) : ℝ :=
  (Real.exp (-u) * (u + u ^ 2)) / ‖z‖

theorem bessel_bounds_complex_error_majorant_integrable (z : ℂ) :
    IntegrableOn (besselBoundsComplexErrorMajorant z) (Ioi 0) := by
  have h := ((bessel_second_power_exp_integrable 1).add
    (bessel_second_power_exp_integrable 2)).div_const ‖z‖
  change Integrable (besselBoundsComplexErrorMajorant z) (volume.restrict (Ioi (0 : ℝ)))
  convert h using 1
  funext u
  dsimp [besselBoundsComplexErrorMajorant]
  ring

theorem bessel_bounds_complex_error_majorant_integral (z : ℂ) :
    (∫ u : ℝ in Ioi 0, besselBoundsComplexErrorMajorant z u) = 3 / ‖z‖ := by
  have heq : besselBoundsComplexErrorMajorant z =
      (fun u : ℝ => (u ^ 1 * Real.exp (-u) + u ^ 2 * Real.exp (-u)) / ‖z‖) := by
    funext u
    dsimp [besselBoundsComplexErrorMajorant]
    ring
  rw [heq, integral_div, integral_add (bessel_second_power_exp_integrable 1)
    (bessel_second_power_exp_integrable 2), bessel_bounds_power_exp_integral,
    bessel_bounds_power_exp_integral]
  norm_num

/-- An actual uniform O(1/|z|) remainder on the entire principal slit. -/
theorem bessel_bounds_complex_scaled_value_error {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ‖Complex.exp z * besselK1CanonicalState z - besselSecondUnitConstant‖ ≤ 3 / ‖z‖ := by
  have h0 : IntegrableOn (fun u : ℝ => ((Real.exp (-u) * Real.sqrt (2 * u) : ℝ) : ℂ)) (Ioi 0) := by
    exact (bessel_second_rescaled_majorant_integrable).mono'
      ((by fun_prop : Continuous (fun u : ℝ => ((Real.exp (-u) * Real.sqrt (2 * u) : ℝ) : ℂ))).aestronglyMeasurable)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have h := bessel_second_rescaled_bound (x := 1) (u := u) (by norm_num) hu.le
        have hs : Real.sqrt (2 * u) ≤ Real.sqrt (2 * u + u ^ 2 / 1) :=
          Real.sqrt_le_sqrt (by nlinarith)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        rw [besselSecondRescaledTerm, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
        exact (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans h)
  have hC : besselSecondUnitConstant =
      ∫ u : ℝ in Ioi 0, ((Real.exp (-u) * Real.sqrt (2 * u) : ℝ) : ℂ) := by
    calc
      _ = (((∫ u : ℝ in Ioi 0, Real.exp (-u) * Real.sqrt (2 * u)) : ℝ) : ℂ) := by
        rw [bessel_second_unit_integral]
        rfl
      _ = _ := integral_ofReal.symm
  rw [← bessel_bounds_complex_integral_identity hz, hC]
  unfold besselBoundsComplexIntegral
  rw [← integral_sub (bessel_bounds_complex_integrable hz) h0]
  calc
    _ ≤ ∫ u : ℝ in Ioi 0,
        ‖besselBoundsComplexTerm z u - ((Real.exp (-u) * Real.sqrt (2 * u) : ℝ) : ℂ)‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ in Ioi 0, besselBoundsComplexErrorMajorant z u := by
      apply integral_mono_ae ((bessel_bounds_complex_integrable hz).sub h0).norm
        (bessel_bounds_complex_error_majorant_integrable z)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have heq : besselBoundsComplexTerm z u - ((Real.exp (-u) * Real.sqrt (2 * u) : ℝ) : ℂ) =
          (Real.exp (-u) : ℂ) *
            (besselSecondSqrt (besselBoundsRadicand z u) - (Real.sqrt (2 * u) : ℂ)) := by
        simp [besselBoundsComplexTerm, mul_sub]
      change ‖besselBoundsComplexTerm z u - ((Real.exp (-u) * Real.sqrt (2 * u) : ℝ) : ℂ)‖ ≤ _
      rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have h := mul_le_mul_of_nonneg_left (bessel_bounds_sqrt_error_coarse hz hu) (Real.exp_pos (-u)).le
      simpa [besselBoundsComplexErrorMajorant, mul_div_assoc] using h
    _ = _ := bessel_bounds_complex_error_majorant_integral z

#print axioms bessel_bounds_complex_scaled_value_error

end RWZ
