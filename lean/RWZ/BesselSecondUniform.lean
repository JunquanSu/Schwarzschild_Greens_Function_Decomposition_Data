import RWZ.BesselSecondStateInfinity

/-! Explicit uniform bounds with the physical exp(-Re z) rate for both
canonical scalar rows. Re z>=1 is printed; no sector estimate is assumed. -/

namespace RWZ
open Complex Filter MeasureTheory Set
open scoped Topology NNReal Real

theorem bessel_second_exp_monomial_integral (n : ℕ) :
    (∫ u : ℝ in Ioi 0, u ^ n * Real.exp (-u)) = (n.factorial : ℝ) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (n : ℝ) + 1) (r := 1) (by positivity) (by norm_num)
  simpa only [add_sub_cancel_right, Real.rpow_natCast, one_mul, one_div,
    inv_one, Real.one_rpow, Real.Gamma_nat_eq_factorial] using h

theorem bessel_second_rescaled_integrable {r : ℝ} (hr : 1 ≤ r) :
    IntegrableOn (besselSecondRescaledTerm r) (Ioi 0) := by
  apply bessel_second_rescaled_majorant_integrable.mono'
  · exact (by unfold besselSecondRescaledTerm; fun_prop : Continuous (besselSecondRescaledTerm r)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact bessel_second_rescaled_bound hr hu.le

theorem bessel_second_first_rescaled_integrable {r : ℝ} (hr : 1 ≤ r) :
    IntegrableOn (besselSecondFirstRescaledTerm r) (Ioi 0) := by
  apply bessel_second_first_rescaled_majorant.mono'
  · exact (by unfold besselSecondFirstRescaledTerm besselSecondRescaledTerm; fun_prop :
      Continuous (besselSecondFirstRescaledTerm r)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact bessel_second_first_rescaled_bound hr hu.le

theorem bessel_second_rescaled_le_two {r : ℝ} (hr : 1 ≤ r) :
    besselSecondRescaledIntegral r ≤ 2 := by
  have hmaj : (∫ u : ℝ in Ioi 0, (u + 1) * Real.exp (-u)) = 2 := by
    have heq : (fun u : ℝ => (u + 1) * Real.exp (-u)) =
        (fun u : ℝ => u ^ 1 * Real.exp (-u) + u ^ 0 * Real.exp (-u)) := by funext u; ring
    rw [heq, integral_add (bessel_second_power_exp_integrable 1) (bessel_second_power_exp_integrable 0),
      bessel_second_exp_monomial_integral, bessel_second_exp_monomial_integral]
    norm_num
  rw [← hmaj]
  apply integral_mono_ae (bessel_second_rescaled_integrable hr) bessel_second_rescaled_majorant_integrable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using bessel_second_rescaled_bound hr hu.le)

theorem bessel_second_quadratic_exp_integral :
    (∫ u : ℝ in Ioi 0, (u + 1) ^ 2 * Real.exp (-u)) = 5 := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let f : ℕ → ℝ → ℝ := fun n u => u ^ n * Real.exp (-u)
  have h0 : Integrable (f 0) μ := bessel_second_power_exp_integrable 0
  have h1 : Integrable (f 1) μ := bessel_second_power_exp_integrable 1
  have h2 : Integrable (f 2) μ := bessel_second_power_exp_integrable 2
  have hc : Integrable (fun u => (2 : ℝ) * f 1 u) μ := h1.const_mul 2
  have hs : Integrable (fun u => f 2 u + 2 * f 1 u) μ := h2.add hc
  have heq : (fun u : ℝ => (u + 1) ^ 2 * Real.exp (-u)) =
      (fun u => (f 2 u + 2 * f 1 u) + f 0 u) := by funext u; dsimp [f]; ring
  rw [heq]
  change (∫ u, (f 2 u + 2 * f 1 u) + f 0 u ∂μ) = (5 : ℝ)
  rw [integral_add hs h0, integral_add h2 hc, integral_const_mul]
  change (∫ u : ℝ in Ioi 0, u ^ 2 * Real.exp (-u)) +
    2 * (∫ u : ℝ in Ioi 0, u ^ 1 * Real.exp (-u)) +
      (∫ u : ℝ in Ioi 0, u ^ 0 * Real.exp (-u)) = 5
  rw [bessel_second_exp_monomial_integral, bessel_second_exp_monomial_integral,
    bessel_second_exp_monomial_integral]
  norm_num

theorem bessel_second_first_rescaled_le_five {r : ℝ} (hr : 1 ≤ r) :
    besselSecondFirstRescaledIntegral r ≤ 5 := by
  rw [← bessel_second_quadratic_exp_integral]
  apply integral_mono_ae (bessel_second_first_rescaled_integrable hr) bessel_second_first_rescaled_majorant
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using bessel_second_first_rescaled_bound hr hu.le)

theorem bessel_second_complex_moment_norm_le (n : ℕ) (z : ℂ) :
    ‖besselSecondLaplaceMoment n z‖ ≤ besselSecondRealMoment n z.re := by
  calc
    _ ≤ ∫ t : ℝ in Ioi 1, ‖besselSecondLaplaceTerm n z t‖ := norm_integral_le_integral_norm _
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht₀ : 0 ≤ t := le_trans (by norm_num : (0 : ℝ) ≤ 1) ht.le
      simp [besselSecondLaplaceTerm, norm_mul, norm_pow, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ht₀, Complex.norm_exp, Complex.mul_re, Real.sqrt_nonneg]

theorem bessel_second_normalized_real_moments {r : ℝ} (hr : 1 ≤ r) :
    (Real.exp r * Real.sqrt r * r) * besselSecondRealMoment 0 r ≤ 2 ∧
    (Real.exp r * Real.sqrt r * r) * besselSecondRealMoment 1 r ≤ 5 := by
  have hr₀ : 0 < r := by linarith
  have h0 := bessel_second_laplace_rescale hr₀
  have heq : besselSecondLaplaceReal r = r * besselSecondRealMoment 0 r := by
    unfold besselSecondLaplaceReal besselSecondRealMoment
    simp only [pow_zero, one_mul]
  rw [heq] at h0
  have h1 := bessel_second_first_rescale hr₀
  constructor
  · calc
      _ = besselSecondRescaledIntegral r := by rw [← h0]; ring
      _ ≤ _ := bessel_second_rescaled_le_two hr
  · calc
      _ = besselSecondFirstRescaledIntegral r := h1
      _ ≤ _ := bessel_second_first_rescaled_le_five hr

theorem bessel_K1_canonical_uniform_value_bound {z : ℂ} (hz : 1 ≤ z.re) :
    (Real.exp z.re * Real.sqrt z.re * z.re) * ‖besselK1Canonical z‖ ≤ 2 * ‖z‖ := by
  have hz₀ : 0 < z.re := by linarith
  rw [bessel_K1_canonical_eq_laplace hz₀]
  unfold besselK1Laplace
  rw [norm_mul]
  have hn := mul_le_mul_of_nonneg_left (bessel_second_complex_moment_norm_le 0 z)
    (by positivity : 0 ≤ Real.exp z.re * Real.sqrt z.re * z.re)
  have hm := (bessel_second_normalized_real_moments hz).1
  have h := mul_le_mul_of_nonneg_left (hn.trans hm) (norm_nonneg z)
  simpa only [mul_comm, mul_left_comm, mul_assoc] using h

theorem bessel_K1_canonical_uniform_deriv_bound {z : ℂ} (hz : 1 ≤ z.re) :
    (Real.exp z.re * Real.sqrt z.re * z.re) * ‖deriv besselK1Canonical z‖ ≤ 2 + 5 * ‖z‖ := by
  have hz₀ : 0 < z.re := by linarith
  rw [bessel_K1_canonical_laplace_deriv hz₀, (bessel_K1_laplace_hasDerivAt hz₀).deriv]
  have hc : 0 ≤ Real.exp z.re * Real.sqrt z.re * z.re := by positivity
  have h0 := mul_le_mul_of_nonneg_left (bessel_second_complex_moment_norm_le 0 z) hc
  have h1 := mul_le_mul_of_nonneg_left (bessel_second_complex_moment_norm_le 1 z) hc
  have hm := bessel_second_normalized_real_moments hz
  have h0' := h0.trans hm.1
  have h1' := mul_le_mul_of_nonneg_left (h1.trans hm.2) (norm_nonneg z)
  have ht := mul_le_mul_of_nonneg_left (norm_add_le (besselSecondLaplaceMoment 0 z)
    (z * besselSecondLaplaceMoment 1 z)) hc
  rw [norm_mul] at ht
  nlinarith

end RWZ
