import RWZ.BesselSecondLaplaceODE
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Dominated-convergence construction of the large-positive-argument unit
constant. The rescaling identity with the actual Laplace object is separate. -/

namespace RWZ
open Complex Filter MeasureTheory Set
open scoped Topology NNReal Real

noncomputable def besselSecondRescaledTerm (x u : ℝ) : ℝ :=
  Real.exp (-u) * Real.sqrt (2 * u + u ^ 2 / x)

noncomputable def besselSecondRescaledIntegral (x : ℝ) : ℝ :=
  ∫ u : ℝ in Ioi 0, besselSecondRescaledTerm x u

theorem bessel_second_rescaled_bound {x u : ℝ} (hx : 1 ≤ x) (hu : 0 ≤ u) :
    ‖besselSecondRescaledTerm x u‖ ≤ (u + 1) * Real.exp (-u) := by
  have hxp : 0 < x := by linarith
  have hs : Real.sqrt (2 * u + u ^ 2 / x) ≤ u + 1 := by
    apply Real.sqrt_le_iff.2
    constructor
    · linarith
    · have hd : u ^ 2 / x ≤ u ^ 2 := (div_le_self (sq_nonneg _) hx)
      nlinarith
  unfold besselSecondRescaledTerm
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hs (Real.exp_pos (-u)).le

theorem bessel_second_rescaled_majorant_integrable :
    IntegrableOn (fun u : ℝ => (u + 1) * Real.exp (-u)) (Ioi 0) := by
  have hd := (integrableOn_exp_mul_Ioi (by norm_num : (-1 / 2 : ℝ) < 0) 0).const_mul 3
  apply hd.mono'
  · exact (by fun_prop : Continuous (fun u : ℝ => (u + 1) * Real.exp (-u))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    have he : Real.exp (-u) ≤ Real.exp ((-1 / 2 : ℝ) * u) := by
      apply Real.exp_le_exp.mpr
      linarith
    have hp := bessel_second_polynomial_exp_bound 1 (r := 1) (t := u) (by norm_num) hu.le
    norm_num [besselSecondExpConstant] at hp
    rw [show -(1 / 2 * u) = (-1 / 2 : ℝ) * u by ring] at hp
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith

theorem bessel_second_rescaled_pointwise (u : ℝ) :
    Tendsto (fun x : ℝ => besselSecondRescaledTerm x u) atTop
      (𝓝 (Real.exp (-u) * Real.sqrt (2 * u))) := by
  have hdiv := tendsto_inv_atTop_zero.const_mul (u ^ 2)
  have harg : Tendsto (fun x : ℝ => 2 * u + u ^ 2 / x) atTop (𝓝 (2 * u)) := by
    simpa only [div_eq_mul_inv, mul_zero, add_zero] using (tendsto_const_nhds (x := 2 * u)).add hdiv
  exact (Real.continuous_sqrt.tendsto (2 * u)).comp harg |>.const_mul _

theorem bessel_second_rescaled_tendsto_integral :
    Tendsto besselSecondRescaledIntegral atTop
      (𝓝 (∫ u : ℝ in Ioi 0, Real.exp (-u) * Real.sqrt (2 * u))) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => (u + 1) * Real.exp (-u))
  · exact Eventually.of_forall fun x =>
      (by unfold besselSecondRescaledTerm; fun_prop : Continuous (besselSecondRescaledTerm x)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact bessel_second_rescaled_bound hx hu.le
  · exact bessel_second_rescaled_majorant_integrable
  · exact Eventually.of_forall bessel_second_rescaled_pointwise

theorem bessel_second_unit_integral :
    (∫ u : ℝ in Ioi 0, Real.exp (-u) * Real.sqrt (2 * u)) = Real.sqrt (Real.pi / 2) := by
  have hI : (∫ u : ℝ in Ioi 0, Real.exp (-u) * Real.sqrt (2 * u)) =
      Real.sqrt 2 * (∫ u : ℝ in Ioi 0, u ^ ((3 / 2 : ℝ) - 1) * Real.exp (-(1 * u))) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    dsimp only
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [Real.sqrt_eq_rpow]
    norm_num
    ring
  rw [hI, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 1)]
  norm_num
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  apply (eq_div_iff hn).2
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc
    _ = (Real.sqrt 2 ^ 2 / 2) * Real.sqrt Real.pi := by ring
    _ = _ := by rw [hs]; norm_num

theorem bessel_second_rescaled_unit_limit :
    Tendsto besselSecondRescaledIntegral atTop (𝓝 (Real.sqrt (Real.pi / 2))) := by
  rw [← bessel_second_unit_integral]
  exact bessel_second_rescaled_tendsto_integral

noncomputable def besselSecondLaplaceReal (x : ℝ) : ℝ :=
  x * ∫ t : ℝ in Ioi 1, Real.exp (-x * t) * Real.sqrt (t ^ 2 - 1)

theorem bessel_second_laplace_ofReal (x : ℝ) :
    besselK1Laplace (x : ℂ) = (besselSecondLaplaceReal x : ℂ) := by
  unfold besselK1Laplace besselSecondLaplaceMoment besselSecondLaplaceReal
  rw [Complex.ofReal_mul]
  congr 1
  calc
    _ = ∫ t : ℝ in Ioi 1, ((Real.exp (-x * t) * Real.sqrt (t ^ 2 - 1) : ℝ) : ℂ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      simp [besselSecondLaplaceTerm, Complex.ofReal_exp]
    _ = _ := integral_ofReal

theorem bessel_second_integral_translate (f : ℝ → ℝ) :
    (∫ t : ℝ in Ioi 1, f t) = ∫ u : ℝ in Ioi 0, f (u + 1) := by
  have h := integral_add_right_eq_self (μ := volume) ((Ioi (1 : ℝ)).indicator f) 1
  have heq : (fun u : ℝ => ((Ioi (1 : ℝ)).indicator f) (u + 1)) =
      (Ioi (0 : ℝ)).indicator (fun u => f (u + 1)) := by
    funext u
    by_cases hu : 0 < u
    · simp [hu, show (1 : ℝ) < u + 1 by linarith]
    · simp [hu, show ¬ (1 : ℝ) < u + 1 by linarith]
  rw [heq] at h
  simpa only [integral_indicator measurableSet_Ioi] using h.symm

theorem bessel_second_laplace_translate (x : ℝ) :
    besselSecondLaplaceReal x = x * Real.exp (-x) *
      (∫ u : ℝ in Ioi 0, Real.exp (-x * u) * Real.sqrt (2 * u + u ^ 2)) := by
  unfold besselSecondLaplaceReal
  rw [bessel_second_integral_translate]
  have heq : (fun u : ℝ => Real.exp (-x * (u + 1)) * Real.sqrt ((u + 1) ^ 2 - 1)) =
      (fun u : ℝ => Real.exp (-x) * (Real.exp (-x * u) * Real.sqrt (2 * u + u ^ 2))) := by
    funext u
    rw [show (u + 1) ^ 2 - 1 = 2 * u + u ^ 2 by ring,
      show -x * (u + 1) = -x + (-x * u) by ring, Real.exp_add]
    ring
  rw [heq, integral_const_mul]
  ring

theorem bessel_second_laplace_rescale {x : ℝ} (hx : 0 < x) :
    Real.exp x * Real.sqrt x * besselSecondLaplaceReal x = besselSecondRescaledIntegral x := by
  have hscale := integral_comp_mul_left_Ioi (besselSecondRescaledTerm x) 0 hx
  simp only [mul_zero, smul_eq_mul] at hscale
  have heq : (fun u : ℝ => besselSecondRescaledTerm x (x * u)) =
      (fun u : ℝ => Real.sqrt x * (Real.exp (-x * u) * Real.sqrt (2 * u + u ^ 2))) := by
    funext u
    unfold besselSecondRescaledTerm
    have harg : 2 * (x * u) + (x * u) ^ 2 / x = x * (2 * u + u ^ 2) := by
      field_simp
      ring
    rw [harg, Real.sqrt_mul hx.le]
    ring
  rw [heq, integral_const_mul] at hscale
  change Real.sqrt x * (∫ u : ℝ in Ioi 0, Real.exp (-x * u) * Real.sqrt (2 * u + u ^ 2)) =
    x⁻¹ * besselSecondRescaledIntegral x at hscale
  rw [bessel_second_laplace_translate]
  calc
    _ = x * (Real.sqrt x * (∫ u : ℝ in Ioi 0, Real.exp (-x * u) * Real.sqrt (2 * u + u ^ 2))) := by
      rw [Real.exp_neg]
      have he := mul_inv_cancel₀ (ne_of_gt (Real.exp_pos x))
      linear_combination (x * Real.sqrt x *
        (∫ u : ℝ in Ioi 0, Real.exp (-x * u) * Real.sqrt (2 * u + u ^ 2))) * he
    _ = _ := by rw [hscale, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]

theorem bessel_K1_laplace_positive_unit_limit :
    Tendsto (fun x : ℝ => (Real.exp x * Real.sqrt x : ℂ) * besselK1Laplace (x : ℂ))
      atTop (𝓝 (Real.sqrt (Real.pi / 2) : ℂ)) := by
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp bessel_second_rescaled_unit_limit
  apply h.congr'
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
  rw [bessel_second_laplace_ofReal]
  change (besselSecondRescaledIntegral x : ℂ) = _
  simpa only [Complex.ofReal_mul] using
    congrArg Complex.ofReal (bessel_second_laplace_rescale hx).symm

end RWZ
