import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Actual half-plane Laplace object and proved domination

DLMF10.32.8 at order one, with Gamma(3/2)=sqrt(pi)/2 from
DLMF5.4.6 and5.5.1, has prefactor z. Equality with the logarithmic
Frobenius construction and unit infinity normalization remain separate.
-/

namespace RWZ
open Complex Filter MeasureTheory Set
open scoped Topology NNReal Real

noncomputable def besselSecondLaplaceTerm (n : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  (-(t : ℂ)) ^ n * Complex.exp (-z * t) * (Real.sqrt (t ^ 2 - 1) : ℂ)

noncomputable def besselSecondLaplaceMoment (n : ℕ) (z : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 1, besselSecondLaplaceTerm n z t

/-- Source-defined Laplace candidate; half-plane admission is proved below. -/
noncomputable def besselK1Laplace (z : ℂ) : ℂ := z * besselSecondLaplaceMoment 0 z

noncomputable def besselSecondExpConstant (n : ℕ) (r : ℝ) : ℝ :=
  (n.factorial : ℝ) / (r / 2) ^ n

theorem bessel_second_polynomial_exp_bound (n : ℕ) {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    t ^ n * Real.exp (-r * t) ≤
      besselSecondExpConstant n r * Real.exp ((-r / 2) * t) := by
  have hf : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hpow : (0 : ℝ) < (r / 2) ^ n := pow_pos (by linarith) n
  have hp := Real.pow_div_factorial_le_exp ((r / 2) * t)
    (mul_nonneg (by linarith : 0 ≤ r / 2) ht) n
  rw [div_le_iff₀ hf, mul_pow] at hp
  have h : t ^ n ≤ besselSecondExpConstant n r * Real.exp ((r / 2) * t) := by
    unfold besselSecondExpConstant
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hpow).2
    simpa only [div_mul_eq_mul_div, mul_comm, mul_left_comm, mul_assoc] using hp
  calc
    _ ≤ (besselSecondExpConstant n r * Real.exp ((r / 2) * t)) * Real.exp (-r * t) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem bessel_second_sqrt_le {t : ℝ} (ht : 1 < t) : Real.sqrt (t ^ 2 - 1) ≤ t := by
  apply Real.sqrt_le_iff.2
  constructor <;> linarith

/-- A uniform integrable majorant whenever Re z is bounded below by r>0. -/
theorem bessel_second_laplace_term_bound (n : ℕ) {z : ℂ} {r t : ℝ}
    (hr : 0 < r) (hz : r ≤ z.re) (ht : 1 < t) :
    ‖besselSecondLaplaceTerm n z t‖ ≤
      besselSecondExpConstant (n + 1) r * Real.exp ((-r / 2) * t) := by
  have ht₀ : 0 ≤ t := by linarith
  have he : Real.exp (-z.re * t) ≤ Real.exp (-r * t) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  calc
    _ = t ^ n * Real.exp (-z.re * t) * Real.sqrt (t ^ 2 - 1) := by
      simp [besselSecondLaplaceTerm, norm_mul, norm_pow, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ht₀, Complex.norm_exp, Complex.mul_re,
        Real.sqrt_nonneg]
    _ ≤ t ^ n * Real.exp (-r * t) * t := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left he (pow_nonneg ht₀ _))
        (bessel_second_sqrt_le ht) (Real.sqrt_nonneg _) (by positivity)
    _ = t ^ (n + 1) * Real.exp (-r * t) := by rw [pow_succ]; ring
    _ ≤ _ := bessel_second_polynomial_exp_bound (n + 1) hr ht₀

theorem bessel_second_laplace_integrable (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (besselSecondLaplaceTerm n z) (Ioi 1) := by
  have hdom := (integrableOn_exp_mul_Ioi (by linarith : -z.re / 2 < 0) 1).const_mul
    (besselSecondExpConstant (n + 1) z.re)
  apply hdom.mono'
  · have hc : Continuous (besselSecondLaplaceTerm n z) := by
      unfold besselSecondLaplaceTerm
      fun_prop
    exact hc.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact bessel_second_laplace_term_bound n hz le_rfl ht

theorem bessel_second_laplace_term_hasDerivAt (n : ℕ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun z => besselSecondLaplaceTerm n z t)
      (besselSecondLaplaceTerm (n + 1) z t) z := by
  have h := (((hasDerivAt_id z).neg.mul_const (t : ℂ)).cexp.const_mul
    ((-(t : ℂ)) ^ n)).mul_const (Real.sqrt (t ^ 2 - 1) : ℂ)
  convert h using 1
  dsimp only [id]
  unfold besselSecondLaplaceTerm
  simp only [pow_succ]
  ring

theorem bessel_second_laplace_moment_hasDerivAt (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (besselSecondLaplaceMoment n) (besselSecondLaplaceMoment (n + 1) z) z := by
  let r := z.re / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hc (m : ℕ) (x : ℂ) : Continuous (besselSecondLaplaceTerm m x) := by
    unfold besselSecondLaplaceTerm
    fun_prop
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (1 : ℝ))) (x₀ := z) (ε := r)
    (F := fun x t => besselSecondLaplaceTerm n x t)
    (F' := fun x t => besselSecondLaplaceTerm (n + 1) x t)
    (bound := fun t => besselSecondExpConstant (n + 2) r * Real.exp ((-r / 2) * t)) hr
    (Eventually.of_forall fun x => (hc n x).aestronglyMeasurable)
    (bessel_second_laplace_integrable n hz) (hc (n + 1) z).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro x hx
      have hx' : ‖z - x‖ < r := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx
      have hre := Complex.re_le_norm (z - x)
      simp only [Complex.sub_re] at hre
      have hxr : r ≤ x.re := by dsimp [r] at *; linarith
      exact bessel_second_laplace_term_bound (n + 1) hr hxr ht)
    ((integrableOn_exp_mul_Ioi (by linarith : -r / 2 < 0) 1).const_mul
      (besselSecondExpConstant (n + 2) r))
    (by
      filter_upwards [] with t
      intro x _
      exact bessel_second_laplace_term_hasDerivAt n x t)
  exact h.2

theorem bessel_second_laplace_analytic :
    AnalyticOnNhd ℂ besselK1Laplace {z : ℂ | 0 < z.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro z hz
  exact ((hasDerivAt_id z).mul (bessel_second_laplace_moment_hasDerivAt 0 hz)).differentiableAt.differentiableWithinAt

theorem bessel_second_laplace_moment_bound (n : ℕ) {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hz : r ≤ z.re) :
    ‖besselSecondLaplaceMoment n z‖ ≤
      besselSecondExpConstant (n + 1) r * (2 / r) * Real.exp (-r / 2) := by
  have hi := bessel_second_laplace_integrable n (lt_of_lt_of_le hr hz)
  have hd := (integrableOn_exp_mul_Ioi (by linarith : -r / 2 < 0) 1).const_mul
    (besselSecondExpConstant (n + 1) r)
  calc
    _ ≤ ∫ t : ℝ in Ioi 1, ‖besselSecondLaplaceTerm n z t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ in Ioi 1, besselSecondExpConstant (n + 1) r * Real.exp ((-r / 2) * t) := by
      apply integral_mono_ae hi.norm hd
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact bessel_second_laplace_term_bound n hr hz ht
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -r / 2 < 0) 1]
      simp only [mul_one]
      ring

theorem bessel_K1_laplace_bound {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : r ≤ z.re) :
    ‖besselK1Laplace z‖ ≤ ‖z‖ * (4 / r ^ 2) * Real.exp (-r / 2) := by
  unfold besselK1Laplace
  rw [norm_mul]
  have h := mul_le_mul_of_nonneg_left (bessel_second_laplace_moment_bound 0 hr hz) (norm_nonneg z)
  convert h using 1
  norm_num [besselSecondExpConstant]
  ring

end RWZ
