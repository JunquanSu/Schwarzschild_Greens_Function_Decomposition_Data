import RWZ.BesselMatch

/-! Actual nearzero amplitudes from the explicit convergent factorial and
logarithmic series. DLMF10.25.2/10.31.1 are normalization locators; the
series and their convergence have already been proved in the frozen input.
The finite constants below are explicit convergent sums, not assumed bounds. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

noncomputable def besselMatchAmplitudeConstant : ℝ :=
  1 + (∑' n, ‖besselRegularAuxCoeff 0 n‖) + (∑' n, ‖besselRegularAuxCoeff 1 n‖) +
    (∑' n, ‖besselSecondCoeff 0 n‖) + (∑' n, ‖besselSecondCoeff 1 n‖)

theorem bessel_match_amplitude_constant_ge_one : 1 ≤ besselMatchAmplitudeConstant := by
  unfold besselMatchAmplitudeConstant
  have hA0 := tsum_nonneg (fun n => norm_nonneg (besselRegularAuxCoeff 0 n))
  have hA1 := tsum_nonneg (fun n => norm_nonneg (besselRegularAuxCoeff 1 n))
  have hB0 := tsum_nonneg (fun n => norm_nonneg (besselSecondCoeff 0 n))
  have hB1 := tsum_nonneg (fun n => norm_nonneg (besselSecondCoeff 1 n))
  linarith

theorem bessel_match_series_unit_bound (a : ℕ → ℂ)
    (ha : Summable (fun n => ‖a n‖)) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖∑' n, a n * w ^ n‖ ≤ ∑' n, ‖a n‖ := by
  have hb : Summable (fun n => ‖a n * w ^ n‖) := by
    apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ ha
    intro n
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)
  exact (norm_tsum_le_tsum_norm hb).trans
    (Summable.tsum_le_tsum (fun n => by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)) hb ha)

theorem bessel_match_aux_unit_bound (j : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖besselRegularAux j w‖ ≤ ∑' n, ‖besselRegularAuxCoeff j n‖ := by
  apply bessel_match_series_unit_bound _ _ hw
  simpa using bessel_aux_norm_summable j 1

theorem bessel_match_second_series_unit_bound (j : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖besselSecondSeries j w‖ ≤ ∑' n, ‖besselSecondCoeff j n‖ := by
  apply bessel_match_series_unit_bound _ _ hw
  simpa using bessel_second_series_norm_summable j 1

/-- All four explicit amplitudes used by the actual local formulas. -/
theorem bessel_match_actual_amplitude_bounds {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖besselRegularAux 0 (z ^ 2 / 4)‖ ≤ besselMatchAmplitudeConstant ∧
    ‖besselRegularAux 1 (z ^ 2 / 4)‖ ≤ besselMatchAmplitudeConstant ∧
    ‖besselSecondSeries 0 (z ^ 2 / 4)‖ ≤ besselMatchAmplitudeConstant ∧
    ‖besselSecondSeries 1 (z ^ 2 / 4)‖ ≤ besselMatchAmplitudeConstant := by
  have hw : ‖z ^ 2 / 4‖ ≤ 1 := by
    rw [norm_div, norm_pow]
    norm_num only [norm_ofNat]
    nlinarith [norm_nonneg z]
  have hA0 := bessel_match_aux_unit_bound 0 hw
  have hA1 := bessel_match_aux_unit_bound 1 hw
  have hB0 := bessel_match_second_series_unit_bound 0 hw
  have hB1 := bessel_match_second_series_unit_bound 1 hw
  have h0 := tsum_nonneg (fun n => norm_nonneg (besselRegularAuxCoeff 0 n))
  have h1 := tsum_nonneg (fun n => norm_nonneg (besselRegularAuxCoeff 1 n))
  have h2 := tsum_nonneg (fun n => norm_nonneg (besselSecondCoeff 0 n))
  have h3 := tsum_nonneg (fun n => norm_nonneg (besselSecondCoeff 1 n))
  unfold besselMatchAmplitudeConstant
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- Explicit log control on the actual principal slit, including approach to zero. -/
theorem bessel_match_log_weight {z : ℂ} (hz : z ∈ Complex.slitPlane) (hr : ‖z‖ ≤ 1) :
    ‖z‖ ^ 2 * ‖Complex.log z‖ ≤ 1 + Real.pi := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hz)
  have hlog : Real.log ‖z‖ ≤ 0 := Real.log_nonpos hn.le hr
  have hmul : ‖z‖ * |Real.log ‖z‖| ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hn)
    rw [Real.log_inv] at h
    have hp := mul_le_mul_of_nonneg_left h hn.le
    rw [mul_sub, mul_inv_cancel₀ hn.ne', mul_one] at hp
    rw [abs_of_nonpos hlog]
    nlinarith
  have hlog2 : ‖z‖ ^ 2 * |Real.log ‖z‖| ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ ‖z‖ * |Real.log ‖z‖|)
    nlinarith
  have h := Complex.norm_le_abs_re_add_abs_im (Complex.log z)
  rw [Complex.log_re, Complex.log_im] at h
  have ha := Complex.abs_arg_le_pi z
  have hm := mul_le_mul_of_nonneg_left (h.trans (add_le_add_left ha _)) (sq_nonneg ‖z‖)
  have hr2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith
  have hp := mul_le_mul_of_nonneg_right hr2 Real.pi_pos.le
  nlinarith

/-- Actual regular scalar and its derivative have the required local powers. -/
theorem bessel_match_regular_raw_nearzero {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖besselI1 z‖ ≤ besselMatchAmplitudeConstant * ‖z‖ ∧
      ‖deriv besselI1 z‖ ≤ 2 * besselMatchAmplitudeConstant := by
  have h := bessel_match_actual_amplitude_bounds hz
  have hM : 0 ≤ besselMatchAmplitudeConstant := le_trans (by norm_num) bessel_match_amplitude_constant_ge_one
  have hw : ‖z ^ 2 / 4‖ ≤ 1 := by
    rw [norm_div, norm_pow]
    norm_num only [norm_ofNat]
    nlinarith [norm_nonneg z]
  constructor
  · rw [bessel_I1_eq_aux, norm_mul, norm_div]
    norm_num only [norm_ofNat]
    have hb := mul_le_mul_of_nonneg_left h.1 (by positivity : 0 ≤ ‖z‖ / 2)
    nlinarith [norm_nonneg z]
  · rw [bessel_I1_deriv]
    have hb := norm_add_le (besselRegularAux 0 (z ^ 2 / 4) / 2)
      ((z ^ 2 / 4) * besselRegularAux 1 (z ^ 2 / 4))
    have hfirst : besselI1First z = besselRegularAux 0 (z ^ 2 / 4) / 2 +
        (z ^ 2 / 4) * besselRegularAux 1 (z ^ 2 / 4) := by unfold besselI1First; ring
    rw [hfirst]
    rw [norm_div, norm_mul] at hb
    norm_num only [norm_ofNat] at hb
    have hb1 := mul_le_mul hw h.2.1 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith

end RWZ
