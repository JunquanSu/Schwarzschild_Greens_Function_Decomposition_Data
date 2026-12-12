import RWZ.BesselUnitConnectionErrors

/-! Explicit fixed-strip inclusion and uniform inverse-height errors. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

theorem bessel_unit_connection_strip_sector {z : ℂ} {A : ℝ}
    (hx : |z.re| ≤ A) (hy : A ≤ |z.im|) :
    (1 / 2 : ℝ) * ‖z‖ ≤ |z.im| := by
  have hn := Complex.norm_le_abs_re_add_abs_im z
  linarith

noncomputable def besselUnitConnectionStripError (A y : ℝ) : ℝ :=
  2 * Real.exp A * ‖besselSecondUnitConstant⁻¹‖ * (24 / y ^ 2 + 3 / y)

/-- Width A is fixed, height is at least max(A,1). Constants are printed. -/
theorem bessel_unit_connection_strip_rows (upper : Bool) {z : ℂ} {A : ℝ}
    (hx : |z.re| ≤ A) (hy : max A 1 ≤ |z.im|)
    (hz : BesselUnitConnectionHalf upper z) :
    ‖besselSecondScaledRegularState z - besselUnitConnectionLeading upper z‖ ≤
      besselUnitConnectionStripError A |z.im| ∧
    ‖deriv besselSecondScaledRegularState z - besselUnitConnectionLeadingDeriv upper z‖ ≤
      besselUnitConnectionStripError A |z.im| := by
  have hyA := (le_max_left A 1).trans hy
  have hy1 := (le_max_right A 1).trans hy
  have hypos : 0 < |z.im| := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hy1
  have hn : 0 < ‖z‖ := lt_of_lt_of_le hypos (Complex.abs_im_le_norm z)
  have hh := bessel_unit_connection_sector_rows upper (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hz (bessel_unit_connection_strip_sector hx hyA)
  have hweight : Real.exp z.re + Real.exp (-z.re) ≤ 2 * Real.exp A := by
    have h1 := Real.exp_le_exp.mpr ((le_abs_self z.re).trans hx)
    have h2 := Real.exp_le_exp.mpr ((neg_le_abs z.re).trans hx)
    linarith
  have h3 : 3 / ‖z‖ ≤ 3 / |z.im| :=
    div_le_div_of_nonneg_left (by norm_num) hypos (Complex.abs_im_le_norm z)
  have h24 : 12 / ((1 / 2) * ‖z‖ ^ 2) ≤ 24 / |z.im| ^ 2 := by
    have hs : |z.im| ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [Complex.abs_im_le_norm z]
    calc
      _ = 24 / ‖z‖ ^ 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) hs
  have hD : besselUnitConnectionDerivError (1 / 2) z ≤
      besselUnitConnectionStripError A |z.im| := by
    unfold besselUnitConnectionDerivError besselUnitConnectionStripError
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right hweight (norm_nonneg _)) (add_le_add h24 h3)
      (by positivity) (by positivity)
  have hVD : besselUnitConnectionValueError z ≤ besselUnitConnectionDerivError (1 / 2) z := by
    unfold besselUnitConnectionValueError besselUnitConnectionDerivError
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hp : 0 ≤ 12 / ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by positivity
    linarith
  exact ⟨hh.1.trans (hVD.trans hD), hh.2.trans hD⟩

theorem bessel_unit_connection_strip_error_tendsto (A : ℝ) :
    Tendsto (besselUnitConnectionStripError A) atTop (𝓝 0) := by
  have hi : Tendsto (fun y : ℝ => 1 / y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun y : ℝ => 24 / y ^ 2) atTop (𝓝 0) := by
    simpa [div_pow] using (hi.pow 2).const_mul 24
  have h3 : Tendsto (fun y : ℝ => 3 / y) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  change Tendsto (fun y : ℝ => _ * (24 / y ^ 2 + 3 / y)) atTop (𝓝 0)
  simpa only [zero_add, mul_zero] using
    (h2.add h3).const_mul (2 * Real.exp A * ‖besselSecondUnitConstant⁻¹‖)

/-- Uniform absolute errors tend to zero on every fixed vertical strip, both phases. -/
theorem bessel_unit_connection_strip_uniform (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, max A 1 ≤ R ∧ ∀ (upper : Bool) (z : ℂ),
      |z.re| ≤ A → R ≤ |z.im| → BesselUnitConnectionHalf upper z →
      ‖besselSecondScaledRegularState z - besselUnitConnectionLeading upper z‖ < ε ∧
      ‖deriv besselSecondScaledRegularState z - besselUnitConnectionLeadingDeriv upper z‖ < ε := by
  have he : ∀ᶠ y in atTop, besselUnitConnectionStripError A y < ε :=
    (bessel_unit_connection_strip_error_tendsto A).eventually (gt_mem_nhds hε)
  obtain ⟨R, hR⟩ := eventually_atTop.mp he
  refine ⟨max R (max A 1), le_max_right _ _, ?_⟩
  intro upper z hx hy hz
  have h := bessel_unit_connection_strip_rows upper hx ((le_max_right R (max A 1)).trans hy) hz
  have hsmall := hR |z.im| ((le_max_left R (max A 1)).trans hy)
  exact ⟨h.1.trans_lt hsmall, h.2.trans_lt hsmall⟩

end RWZ
