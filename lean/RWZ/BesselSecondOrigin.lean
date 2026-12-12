import RWZ.BesselSecondInfinity
import RWZ.BesselSecondSolution

/-! Small-positive-argument normalization of the defining Laplace object.
No desired pole coefficient or Wronskian is a premise. -/

namespace RWZ
open Complex Filter MeasureTheory Set
open scoped Topology NNReal Real

noncomputable def besselSecondRealMoment (n : ℕ) (x : ℝ) : ℝ :=
  ∫ t : ℝ in Ioi 1, t ^ n * Real.exp (-x * t) * Real.sqrt (t ^ 2 - 1)

noncomputable def besselSecondOriginTerm (n : ℕ) (x u : ℝ) : ℝ :=
  (Ioi x).indicator (fun u : ℝ => u ^ n * Real.exp (-u) * Real.sqrt (u ^ 2 - x ^ 2)) u

theorem bessel_second_power_exp_integrable (n : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ n * Real.exp (-u)) (Ioi 0) := by
  have hd := (integrableOn_exp_mul_Ioi (by norm_num : (-1 / 2 : ℝ) < 0) 0).const_mul
    (besselSecondExpConstant n 1)
  apply hd.mono'
  · exact (by fun_prop : Continuous (fun u : ℝ => u ^ n * Real.exp (-u))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h := bessel_second_polynomial_exp_bound n (r := 1) (t := u) (by norm_num) hu.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hu.le n) (Real.exp_pos _).le)]
    simpa only [one_mul,
      neg_mul, one_div] using h

theorem bessel_second_origin_term_bound (n : ℕ) {x u : ℝ} (hu : 0 ≤ u) :
    ‖besselSecondOriginTerm n x u‖ ≤ u ^ (n + 1) * Real.exp (-u) := by
  unfold besselSecondOriginTerm
  by_cases hux : u ∈ Ioi x
  · rw [indicator_of_mem hux, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hs : Real.sqrt (u ^ 2 - x ^ 2) ≤ u :=
      Real.sqrt_le_iff.2 ⟨hu, by nlinarith⟩
    have h := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ u ^ n * Real.exp (-u))
    simpa only [pow_succ, mul_assoc, mul_comm, mul_left_comm] using h
  · rw [indicator_of_not_mem hux, norm_zero]
    positivity

theorem bessel_second_origin_pointwise (n : ℕ) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun x : ℝ => besselSecondOriginTerm n x u) (𝓝[>] 0)
      (𝓝 (u ^ (n + 1) * Real.exp (-u))) := by
  have hcont : ContinuousAt (fun x : ℝ => u ^ n * Real.exp (-u) * Real.sqrt (u ^ 2 - x ^ 2)) 0 := by
    fun_prop
  have hlim := hcont.tendsto.mono_left (show (𝓝[>] (0 : ℝ)) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hval : u ^ n * Real.exp (-u) * Real.sqrt (u ^ 2 - (0 : ℝ) ^ 2) =
      u ^ (n + 1) * Real.exp (-u) := by
    rw [zero_pow (by norm_num), sub_zero, Real.sqrt_sq hu.le, pow_succ]
    ring
  rw [hval] at hlim
  apply hlim.congr'
  filter_upwards [(eventually_lt_nhds hu).filter_mono nhdsWithin_le_nhds] with x hx
  simp [besselSecondOriginTerm, hx]

theorem bessel_second_origin_integral_tendsto (n : ℕ) :
    Tendsto (fun x : ℝ => ∫ u : ℝ in Ioi 0, besselSecondOriginTerm n x u) (𝓝[>] 0)
      (𝓝 (∫ u : ℝ in Ioi 0, u ^ (n + 1) * Real.exp (-u))) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => u ^ (n + 1) * Real.exp (-u))
  · apply Eventually.of_forall
    intro x
    apply AEStronglyMeasurable.indicator _ measurableSet_Ioi
    exact (by fun_prop : Continuous (fun u : ℝ => u ^ n * Real.exp (-u) *
      Real.sqrt (u ^ 2 - x ^ 2))).aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact bessel_second_origin_term_bound n hu.le
  · exact bessel_second_power_exp_integrable (n + 1)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact bessel_second_origin_pointwise n hu

theorem bessel_second_origin_integral_eq (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (∫ u : ℝ in Ioi 0, besselSecondOriginTerm n x u) =
      ∫ u : ℝ in Ioi x, u ^ n * Real.exp (-u) * Real.sqrt (u ^ 2 - x ^ 2) := by
  unfold besselSecondOriginTerm
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have hs : Ioi x ∩ Ioi (0 : ℝ) = Ioi x :=
    inter_eq_left.mpr (fun u hu => lt_trans hx hu)
  rw [hs]

theorem bessel_second_origin_rescale (n : ℕ) {x : ℝ} (hx : 0 < x) :
    x ^ (n + 2) * besselSecondRealMoment n x =
      ∫ u : ℝ in Ioi 0, besselSecondOriginTerm n x u := by
  rw [bessel_second_origin_integral_eq n hx]
  have hscale := integral_comp_mul_left_Ioi
    (fun u : ℝ => u ^ n * Real.exp (-u) * Real.sqrt (u ^ 2 - x ^ 2)) 1 hx
  simp only [mul_one, smul_eq_mul] at hscale
  have heq : (fun t : ℝ => (x * t) ^ n * Real.exp (-(x * t)) * Real.sqrt ((x * t) ^ 2 - x ^ 2)) =
      (fun t : ℝ => x ^ (n + 1) * (t ^ n * Real.exp (-x * t) * Real.sqrt (t ^ 2 - 1))) := by
    funext t
    rw [show (x * t) ^ 2 - x ^ 2 = x ^ 2 * (t ^ 2 - 1) by ring,
      Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le, mul_pow, pow_succ]
    simp only [neg_mul]
    ring
  rw [heq, integral_const_mul] at hscale
  change x ^ (n + 1) * besselSecondRealMoment n x =
    x⁻¹ * (∫ u : ℝ in Ioi x, u ^ n * Real.exp (-u) * Real.sqrt (u ^ 2 - x ^ 2)) at hscale
  calc
    _ = x * (x ^ (n + 1) * besselSecondRealMoment n x) := by ring
    _ = _ := by rw [hscale, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]

theorem bessel_second_real_moment_origin_limit (n : ℕ) :
    Tendsto (fun x : ℝ => x ^ (n + 2) * besselSecondRealMoment n x) (𝓝[>] 0)
      (𝓝 ((n + 1).factorial : ℝ)) := by
  have h := bessel_second_origin_integral_tendsto n
  have hval : (∫ u : ℝ in Ioi 0, u ^ (n + 1) * Real.exp (-u)) = ((n + 1).factorial : ℝ) := by
    have hI := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (a := (n + 2 : ℕ)) (r := 1) (by positivity) (by norm_num)
    norm_num only [one_div, inv_one, Real.one_rpow, one_mul, one_mul] at hI
    have hcast : ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast, Real.Gamma_nat_eq_factorial] at hI
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using hI
  rw [hval] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (bessel_second_origin_rescale n hx).symm

theorem bessel_second_moment_ofReal (n : ℕ) (x : ℝ) :
    besselSecondLaplaceMoment n (x : ℂ) = (-1 : ℂ) ^ n * (besselSecondRealMoment n x : ℂ) := by
  unfold besselSecondLaplaceMoment besselSecondRealMoment
  calc
    _ = ∫ t : ℝ in Ioi 1, (-1 : ℂ) ^ n *
        ((t ^ n * Real.exp (-x * t) * Real.sqrt (t ^ 2 - 1) : ℝ) : ℂ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      have hneg : (-(t : ℂ)) ^ n = (-1 : ℂ) ^ n * (t : ℂ) ^ n := by
        rw [neg_eq_neg_one_mul, mul_pow]
      simp only [besselSecondLaplaceTerm, hneg]
      simp [Complex.ofReal_exp]
      ring
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      exact integral_ofReal

theorem bessel_second_complex_moment_origin_limit (n : ℕ) :
    Tendsto (fun x : ℝ => (x : ℂ) ^ (n + 2) * besselSecondLaplaceMoment n (x : ℂ)) (𝓝[>] 0)
      (𝓝 ((-1 : ℂ) ^ n * ((n + 1).factorial : ℂ))) := by
  have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (bessel_second_real_moment_origin_limit n)).const_mul ((-1 : ℂ) ^ n)
  convert h using 1
  funext x
  dsimp only [Function.comp_apply]
  rw [bessel_second_moment_ofReal]
  push_cast
  ring

theorem bessel_K1_laplace_pole_limit :
    Tendsto (fun x : ℝ => (x : ℂ) * besselK1Laplace (x : ℂ)) (𝓝[>] 0) (𝓝 (1 : ℂ)) := by
  have h := bessel_second_complex_moment_origin_limit 0
  norm_num at h
  convert h using 1
  funext x
  unfold besselK1Laplace
  ring

theorem bessel_K1_laplace_deriv_pole_limit :
    Tendsto (fun x : ℝ => (x : ℂ) ^ 2 * deriv besselK1Laplace (x : ℂ)) (𝓝[>] 0) (𝓝 (-1 : ℂ)) := by
  have h := (bessel_second_complex_moment_origin_limit 0).add
    (bessel_second_complex_moment_origin_limit 1)
  norm_num at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxr : 0 < (x : ℂ).re := by simpa only [Complex.ofReal_re] using hx
  rw [(bessel_K1_laplace_hasDerivAt hxr).deriv]
  ring

end RWZ
