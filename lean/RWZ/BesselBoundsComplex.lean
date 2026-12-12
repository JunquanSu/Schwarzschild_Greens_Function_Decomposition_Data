import RWZ.BesselBoundsBasis
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Complex scaled integral, constructed from the actual principal logarithm.
DLMF10.32.8 supplies only the original RHP Laplace definition. Extending
its exact real rescaling is an obligation proved here, not an assumption.
The independently tested numerical identity is not used by Lean. -/
namespace RWZ
open Complex Filter MeasureTheory Set
open scoped Topology

noncomputable def besselBoundsRadicand (z : ℂ) (u : ℝ) : ℂ :=
  2 * (u : ℂ) + (u : ℂ) ^ 2 / z

noncomputable def besselBoundsComplexTerm (z : ℂ) (u : ℝ) : ℂ :=
  (Real.exp (-u) : ℂ) * besselSecondSqrt (besselBoundsRadicand z u)

noncomputable def besselBoundsComplexIntegral (z : ℂ) : ℂ :=
  ∫ u : ℝ in Ioi 0, besselBoundsComplexTerm z u

/-- Principal sqrt has nonnegative real part, derived from its actual log. -/
theorem bessel_bounds_sqrt_re_nonneg (w : ℂ) : 0 ≤ (besselSecondSqrt w).re := by
  unfold besselSecondSqrt
  rw [Complex.exp_re]
  apply mul_nonneg (Real.exp_pos _).le
  have hlow := Complex.neg_pi_lt_log_im w
  have hhigh := Complex.log_im_le_pi w
  apply Real.cos_nonneg_of_mem_Icc
  simp only [Complex.div_ofNat_im]
  constructor <;> linarith

theorem bessel_bounds_sqrt_norm_sq {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    ‖besselSecondSqrt w‖ ^ 2 = ‖w‖ := by
  rw [← norm_pow, bessel_second_sqrt_sq hw]

/-- The radicand does not cross the cut for any u>0 on the principal slit. -/
theorem bessel_bounds_radicand_slit {z : ℂ} (hz : z ∈ Complex.slitPlane)
    {u : ℝ} (hu : 0 < u) : besselBoundsRadicand z u ∈ Complex.slitPlane := by
  have hn := Complex.slitPlane_ne_zero hz
  rcases hz with hr | hi
  · left
    have hinv : 0 < z⁻¹.re := by
      rw [Complex.inv_re]
      exact div_pos hr (Complex.normSq_pos.mpr hn)
    have heq : (besselBoundsRadicand z u).re = 2 * u + u ^ 2 * z⁻¹.re := by
      simp [besselBoundsRadicand, ← Complex.ofReal_pow, div_eq_mul_inv, Complex.mul_re]
    rw [heq]
    positivity
  · right
    have heq : (besselBoundsRadicand z u).im = -(u ^ 2 * z.im / Complex.normSq z) := by
      simp [besselBoundsRadicand, ← Complex.ofReal_pow, div_eq_mul_inv, Complex.mul_im, Complex.inv_im]
      ring
    rw [heq]
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (pow_ne_zero 2 hu.ne') hi)
      (Complex.normSq_pos.mpr hn).ne')

/-- Pointwise holomorphy is for the actual integrand, not a formal series. -/
theorem bessel_bounds_complex_term_hasDerivAt {z : ℂ} (hz : z ∈ Complex.slitPlane)
    {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun w => besselBoundsComplexTerm w u)
      ((Real.exp (-u) : ℂ) *
        ((besselSecondSqrt (besselBoundsRadicand z u) * ((besselBoundsRadicand z u)⁻¹ / 2)) *
          (-(u : ℂ) ^ 2 / z ^ 2))) z := by
  have hn := Complex.slitPlane_ne_zero hz
  have harg := (((hasDerivAt_id z).inv hn).const_mul ((u : ℂ) ^ 2)).const_add (2 * (u : ℂ))
  have hs := (bessel_second_sqrt_hasDerivAt (bessel_bounds_radicand_slit hz hu)).comp z harg
  convert hs.const_mul (Real.exp (-u) : ℂ) using 1
  dsimp [besselBoundsComplexTerm, besselBoundsRadicand]
  ring

/-- A useful explicit pointwise error; no integral or K identification assumed. -/
theorem bessel_bounds_complex_sqrt_error {z : ℂ} (hz : z ∈ Complex.slitPlane)
    {u : ℝ} (hu : 0 < u) :
    ‖besselSecondSqrt (besselBoundsRadicand z u) - (Real.sqrt (2 * u) : ℂ)‖ ≤
      u ^ 2 / (‖z‖ * Real.sqrt (2 * u)) := by
  let s := besselSecondSqrt (besselBoundsRadicand z u)
  let t : ℝ := Real.sqrt (2 * u)
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  have hs := bessel_bounds_sqrt_re_nonneg (besselBoundsRadicand z u)
  have hsq := bessel_second_sqrt_sq (bessel_bounds_radicand_slit hz hu)
  have htsq : ((t : ℂ) ^ 2) = 2 * (u : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ 2 * u)
  have hden : t ≤ ‖s + (t : ℂ)‖ := by
    have hre := Complex.re_le_norm (s + (t : ℂ))
    simp only [Complex.add_re, Complex.ofReal_re] at hre
    dsimp [s] at hre
    dsimp [t] at *
    linarith
  have hprod : (s - (t : ℂ)) * (s + (t : ℂ)) = (u : ℂ) ^ 2 / z := by
    calc
      _ = s ^ 2 - (t : ℂ) ^ 2 := by ring
      _ = _ := by rw [htsq]; dsimp [s]; rw [hsq]; dsimp [besselBoundsRadicand]; ring
  have hnorm : ‖s - (t : ℂ)‖ * ‖s + (t : ℂ)‖ = u ^ 2 / ‖z‖ := by
    rw [← norm_mul, hprod, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hz)
  have hmul := mul_le_mul_of_nonneg_left hden (norm_nonneg (s - (t : ℂ)))
  apply (le_div_iff₀ (mul_pos hn ht)).2
  have hcross := mul_le_mul_of_nonneg_left (hmul.trans_eq hnorm) hn.le
  rw [mul_div_cancel₀ _ hn.ne'] at hcross
  dsimp [s, t] at *
  nlinarith

end RWZ
