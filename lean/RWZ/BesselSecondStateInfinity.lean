import RWZ.BesselSecondCanonical

/-! Actual derivative-row unit normalization from a second dominated
Laplace moment. No differentiated asymptotic remainder is used. -/

namespace RWZ
open Complex Filter MeasureTheory Set
open scoped Topology NNReal Real

noncomputable def besselSecondFirstRescaledTerm (x u : ℝ) : ℝ :=
  (1 + u / x) * besselSecondRescaledTerm x u

noncomputable def besselSecondFirstRescaledIntegral (x : ℝ) : ℝ :=
  ∫ u : ℝ in Ioi 0, besselSecondFirstRescaledTerm x u

theorem bessel_second_first_rescaled_bound {x u : ℝ} (hx : 1 ≤ x) (hu : 0 ≤ u) :
    ‖besselSecondFirstRescaledTerm x u‖ ≤ (u + 1) ^ 2 * Real.exp (-u) := by
  have hxp : 0 < x := by linarith
  have hd : u / x ≤ u := div_le_self hu hx
  have hpos : 0 ≤ 1 + u / x := by positivity
  have h := mul_le_mul (show 1 + u / x ≤ u + 1 by linarith)
    (bessel_second_rescaled_bound hx hu) (norm_nonneg _) (by linarith : 0 ≤ u + 1)
  simpa only [besselSecondFirstRescaledTerm, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg hpos, pow_two, mul_assoc] using h

theorem bessel_second_first_rescaled_majorant :
    IntegrableOn (fun u : ℝ => (u + 1) ^ 2 * Real.exp (-u)) (Ioi 0) := by
  have h := ((bessel_second_power_exp_integrable 2).add
    ((bessel_second_power_exp_integrable 1).const_mul 2)).add
      (bessel_second_power_exp_integrable 0)
  change Integrable (fun u : ℝ => (u + 1) ^ 2 * Real.exp (-u)) (volume.restrict (Ioi 0))
  convert h using 1
  funext u
  simp only [Pi.add_apply]
  ring

theorem bessel_second_first_rescaled_tendsto :
    Tendsto besselSecondFirstRescaledIntegral atTop (𝓝 (Real.sqrt (Real.pi / 2))) := by
  rw [← bessel_second_unit_integral]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => (u + 1) ^ 2 * Real.exp (-u))
  · exact Eventually.of_forall fun x =>
      (by unfold besselSecondFirstRescaledTerm besselSecondRescaledTerm; fun_prop :
        Continuous (besselSecondFirstRescaledTerm x)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact bessel_second_first_rescaled_bound hx hu.le
  · exact bessel_second_first_rescaled_majorant
  · apply Eventually.of_forall
    intro u
    have hd := tendsto_inv_atTop_zero.const_mul u
    have hpre : Tendsto (fun x : ℝ => 1 + u / x) atTop (𝓝 (1 : ℝ)) := by
      simpa only [div_eq_mul_inv, mul_zero, add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hd
    simpa only [one_mul] using hpre.mul (bessel_second_rescaled_pointwise u)

theorem bessel_second_first_rescale {x : ℝ} (hx : 0 < x) :
    Real.exp x * Real.sqrt x * x * besselSecondRealMoment 1 x = besselSecondFirstRescaledIntegral x := by
  have htranslate : besselSecondRealMoment 1 x = Real.exp (-x) *
      ∫ u : ℝ in Ioi 0, (u + 1) * Real.exp (-x * u) * Real.sqrt (2 * u + u ^ 2) := by
    unfold besselSecondRealMoment
    rw [bessel_second_integral_translate, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    dsimp only
    rw [pow_one, show (u + 1) ^ 2 - 1 = 2 * u + u ^ 2 by ring,
      show -x * (u + 1) = -x + (-x * u) by ring, Real.exp_add]
    ring
  have hscale := integral_comp_mul_left_Ioi (besselSecondFirstRescaledTerm x) 0 hx
  simp only [mul_zero, smul_eq_mul] at hscale
  have heq : (fun u : ℝ => besselSecondFirstRescaledTerm x (x * u)) =
      (fun u : ℝ => Real.sqrt x * ((u + 1) * Real.exp (-x * u) * Real.sqrt (2 * u + u ^ 2))) := by
    funext u
    unfold besselSecondFirstRescaledTerm besselSecondRescaledTerm
    have harg : 2 * (x * u) + (x * u) ^ 2 / x = x * (2 * u + u ^ 2) := by field_simp; ring
    rw [harg, Real.sqrt_mul hx.le]
    field_simp
    ring
  rw [heq, integral_const_mul] at hscale
  change Real.sqrt x * (∫ u : ℝ in Ioi 0, (u + 1) * Real.exp (-x * u) * Real.sqrt (2 * u + u ^ 2)) =
    x⁻¹ * besselSecondFirstRescaledIntegral x at hscale
  rw [htranslate]
  calc
    _ = x * (Real.sqrt x * (∫ u : ℝ in Ioi 0, (u + 1) * Real.exp (-x * u) * Real.sqrt (2 * u + u ^ 2))) := by
      rw [Real.exp_neg]
      have he := mul_inv_cancel₀ (ne_of_gt (Real.exp_pos x))
      linear_combination (x * Real.sqrt x *
        (∫ u : ℝ in Ioi 0, (u + 1) * Real.exp (-x * u) * Real.sqrt (2 * u + u ^ 2))) * he
    _ = _ := by rw [hscale, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]

theorem bessel_second_laplace_deriv_rescaled {x : ℝ} (hx : 0 < x) :
    (Real.exp x * Real.sqrt x : ℂ) * deriv besselK1Laplace (x : ℂ) =
      ((besselSecondRescaledIntegral x / x - besselSecondFirstRescaledIntegral x : ℝ) : ℂ) := by
  have hz : 0 < (x : ℂ).re := by simpa only [Complex.ofReal_re] using hx
  rw [(bessel_K1_laplace_hasDerivAt hz).deriv, bessel_second_moment_ofReal 0,
    bessel_second_moment_ofReal 1]
  have h0 := bessel_second_laplace_rescale hx
  have hzero : besselSecondLaplaceReal x = x * besselSecondRealMoment 0 x := by
    unfold besselSecondLaplaceReal besselSecondRealMoment
    simp only [pow_zero, one_mul]
  rw [hzero] at h0
  have h1 := bessel_second_first_rescale hx
  have hreal : Real.exp x * Real.sqrt x * (besselSecondRealMoment 0 x - x * besselSecondRealMoment 1 x) =
      besselSecondRescaledIntegral x / x - besselSecondFirstRescaledIntegral x := by
    rw [← h0, ← h1]
    field_simp
    ring
  norm_num only [pow_zero, pow_one, one_mul, neg_one_mul, mul_neg, ← sub_eq_add_neg]
  exact_mod_cast hreal

theorem bessel_K1_canonical_deriv_positive_unit_limit :
    Tendsto (fun x : ℝ => (Real.exp x * Real.sqrt x : ℂ) * deriv besselK1Canonical (x : ℂ))
      atTop (𝓝 (-(Real.sqrt (Real.pi / 2) : ℂ))) := by
  have hreal := (bessel_second_rescaled_unit_limit.div_atTop tendsto_id).sub bessel_second_first_rescaled_tendsto
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  simp only [zero_sub, Complex.ofReal_neg] at h
  apply h.congr'
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
  rw [bessel_K1_canonical_laplace_deriv (by simpa only [Complex.ofReal_re] using hx),
    bessel_second_laplace_deriv_rescaled hx]
  rfl

theorem bessel_second_sqrt_ofReal {x : ℝ} (hx : 0 < x) :
    besselSecondSqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  have hsq : Real.exp (Real.log x / 2) ^ 2 = x := by
    rw [pow_two, ← Real.exp_add, show Real.log x / 2 + Real.log x / 2 = Real.log x by ring,
      Real.exp_log hx]
  have heq : Real.exp (Real.log x / 2) = Real.sqrt x := by
    nlinarith [Real.sq_sqrt hx.le, Real.sqrt_nonneg x, Real.exp_pos (Real.log x / 2)]
  have hhalf : Complex.log (x : ℂ) / 2 = ((Real.log x / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log hx.le]
    push_cast
    ring
  unfold besselSecondSqrt
  rw [hhalf, ← Complex.ofReal_exp, heq]

theorem bessel_K1_canonical_state_positive_unit_limit :
    Tendsto (fun x : ℝ => (Real.exp x : ℂ) * besselK1CanonicalState (x : ℂ))
      atTop (𝓝 (Real.sqrt (Real.pi / 2) : ℂ)) := by
  apply bessel_K1_canonical_positive_unit_limit.congr'
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
  unfold besselK1CanonicalState
  rw [bessel_second_sqrt_ofReal hx]
  push_cast
  ring

theorem bessel_K1_canonical_state_deriv_positive_unit_limit :
    Tendsto (fun x : ℝ => (Real.exp x : ℂ) * deriv besselK1CanonicalState (x : ℂ))
      atTop (𝓝 (-(Real.sqrt (Real.pi / 2) : ℂ))) := by
  have hinvR := tendsto_inv_atTop_zero.const_mul (1 / 2 : ℝ)
  have hinv := Complex.continuous_ofReal.continuousAt.tendsto.comp hinvR
  have h := (bessel_K1_canonical_positive_unit_limit.mul hinv).add
    bessel_K1_canonical_deriv_positive_unit_limit
  simp only [mul_zero, Complex.ofReal_zero, zero_add] at h
  apply h.congr'
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
  have hz : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa only [Complex.ofReal_re] using hx)
  have hD := (bessel_second_sqrt_hasDerivAt hz).mul
    ((bessel_K1_canonical_analytic (x : ℂ) hz).differentiableAt.hasDerivAt)
  rw [show deriv besselK1CanonicalState (x : ℂ) = _ from hD.deriv,
    bessel_second_sqrt_ofReal hx]
  dsimp only [Function.comp_apply]
  push_cast
  ring

end RWZ
