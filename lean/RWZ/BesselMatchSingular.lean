import RWZ.BesselMatchAmplitude

/-! Singular column weighted estimates from the actual canonical logarithmic
formula. The anchored physical shift is finite but is never fitted or
identified by an assumed Euler offset. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

noncomputable def besselMatchSingularConstant : ℝ :=
  1 + (6 + 2 * Real.pi + 2 * ‖besselSecondPhysicalShift‖) * besselMatchAmplitudeConstant

theorem bessel_match_singular_constant_ge_one : 1 ≤ besselMatchSingularConstant := by
  have hM := bessel_match_amplitude_constant_ge_one
  unfold besselMatchSingularConstant
  have hp := Real.pi_pos
  have hc := norm_nonneg besselSecondPhysicalShift
  nlinarith

theorem bessel_match_norm_six (a b c d e f : ℂ) :
    ‖a + b + c + d + e + f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ := by
  have h1 := norm_add_le a b
  have h2 := norm_add_le (a + b) c
  have h3 := norm_add_le (a + b + c) d
  have h4 := norm_add_le (a + b + c + d) e
  have h5 := norm_add_le (a + b + c + d + e) f
  linarith

/-- Exact actual formula retaining the canonical shift. -/
theorem bessel_match_K_times_z {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z * besselK1Canonical z = 1 + z * Complex.log z * besselI1 z -
      z ^ 2 / 4 * besselSecondSeries 0 (z ^ 2 / 4) + besselSecondPhysicalShift * z * besselI1 z := by
  have hn := Complex.slitPlane_ne_zero hz
  unfold besselK1Canonical besselSecondShifted besselSecondAux
  field_simp
  ring

/-- Exact derivative formula is obtained before any norm estimate. -/
theorem bessel_match_K_deriv_times_z_sq {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z ^ 2 * deriv besselK1Canonical z = -1 + z * besselI1 z +
      z ^ 2 * Complex.log z * deriv besselI1 z - z ^ 2 / 4 * besselSecondSeries 0 (z ^ 2 / 4) -
      z ^ 4 / 8 * besselSecondSeries 1 (z ^ 2 / 4) +
      besselSecondPhysicalShift * z ^ 2 * deriv besselI1 z := by
  have hn := Complex.slitPlane_ne_zero hz
  have hd := (bessel_second_shift_hasDerivAt besselSecondPhysicalShift hz).deriv
  change deriv besselK1Canonical z = _ at hd
  rw [hd, bessel_I1_deriv]
  unfold besselSecondAuxFirst
  field_simp
  ring

/-- The actual canonical singular scalar has a bounded pole amplitude. -/
theorem bessel_match_K_value_nearzero {z : ℂ} (hz : z ∈ Complex.slitPlane) (hr : ‖z‖ ≤ 1) :
    ‖z‖ * ‖besselK1Canonical z‖ ≤ besselMatchSingularConstant := by
  let r := ‖z‖
  let M := besselMatchAmplitudeConstant
  have hr0 : 0 ≤ r := norm_nonneg z
  have hM : 0 ≤ M := le_trans (by norm_num) bessel_match_amplitude_constant_ge_one
  have hr2 : r ^ 2 ≤ 1 := by dsimp [r]; nlinarith [norm_nonneg z]
  have hI := (bessel_match_regular_raw_nearzero hr).1
  have hB := (bessel_match_actual_amplitude_bounds hr).2.2.1
  have hlog := bessel_match_log_weight hz hr
  have hzi : r * ‖besselI1 z‖ ≤ M := by
    have h := mul_le_mul_of_nonneg_left hI hr0
    dsimp [r, M] at *
    nlinarith
  have hli : r * ‖Complex.log z‖ * ‖besselI1 z‖ ≤ M * (1 + Real.pi) := by
    have h := mul_le_mul_of_nonneg_left hI (mul_nonneg hr0 (norm_nonneg (Complex.log z)))
    dsimp [r, M] at *
    nlinarith [mul_le_mul_of_nonneg_left hlog hM]
  have hbb : r ^ 2 / 4 * ‖besselSecondSeries 0 (z ^ 2 / 4)‖ ≤ M / 4 := by
    have h := mul_le_mul (by linarith : r ^ 2 / 4 ≤ 1 / 4) hB (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    nlinarith
  have hci := mul_le_mul_of_nonneg_left hzi (norm_nonneg besselSecondPhysicalShift)
  have h := bessel_match_norm_six (1 : ℂ) (z * Complex.log z * besselI1 z)
    (-(z ^ 2 / 4 * besselSecondSeries 0 (z ^ 2 / 4)))
    (besselSecondPhysicalShift * z * besselI1 z) 0 0
  simp only [add_zero, norm_zero, norm_one, norm_neg, norm_mul, norm_div, norm_pow, norm_ofNat] at h
  have heq : z * besselK1Canonical z = 1 + z * Complex.log z * besselI1 z +
      -(z ^ 2 / 4 * besselSecondSeries 0 (z ^ 2 / 4)) + besselSecondPhysicalShift * z * besselI1 z := by
    rw [bessel_match_K_times_z hz]
    ring
  rw [← heq, norm_mul] at h
  dsimp [r, M, besselMatchSingularConstant] at *
  nlinarith [Real.pi_pos, norm_nonneg besselSecondPhysicalShift]

/-- Both actual derivative and value poles are controlled, with a single
explicit finite coefficient sum/physical-anchor constant. -/
theorem bessel_match_K_deriv_nearzero {z : ℂ} (hz : z ∈ Complex.slitPlane) (hr : ‖z‖ ≤ 1) :
    ‖z‖ ^ 2 * ‖deriv besselK1Canonical z‖ ≤ besselMatchSingularConstant := by
  let r := ‖z‖
  let M := besselMatchAmplitudeConstant
  have hr0 : 0 ≤ r := norm_nonneg z
  have hM : 0 ≤ M := le_trans (by norm_num) bessel_match_amplitude_constant_ge_one
  have hr2 : r ^ 2 ≤ 1 := by dsimp [r]; nlinarith [norm_nonneg z]
  have hr4 : r ^ 4 ≤ 1 := by nlinarith [sq_nonneg (r ^ 2)]
  have hI := bessel_match_regular_raw_nearzero hr
  have hB := bessel_match_actual_amplitude_bounds hr
  have hlog := bessel_match_log_weight hz hr
  have hzi : r * ‖besselI1 z‖ ≤ M := by
    have h := mul_le_mul_of_nonneg_left hI.1 hr0
    dsimp [r, M] at *
    nlinarith
  have hdi : r ^ 2 * ‖deriv besselI1 z‖ ≤ 2 * M := by
    have h := mul_le_mul hr2 hI.2 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith
  have hli : r ^ 2 * ‖Complex.log z‖ * ‖deriv besselI1 z‖ ≤ (1 + Real.pi) * (2 * M) := by
    exact mul_le_mul hlog hI.2 (norm_nonneg _) (by linarith [Real.pi_pos])
  have hb0 : r ^ 2 / 4 * ‖besselSecondSeries 0 (z ^ 2 / 4)‖ ≤ M / 4 := by
    have h := mul_le_mul (by linarith : r ^ 2 / 4 ≤ 1 / 4) hB.2.2.1 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    nlinarith
  have hb1 : r ^ 4 / 8 * ‖besselSecondSeries 1 (z ^ 2 / 4)‖ ≤ M / 8 := by
    have h := mul_le_mul (by linarith : r ^ 4 / 8 ≤ 1 / 8) hB.2.2.2 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 8)
    nlinarith
  have hci := mul_le_mul_of_nonneg_left hdi (norm_nonneg besselSecondPhysicalShift)
  have h := bessel_match_norm_six (-1 : ℂ) (z * besselI1 z)
    (z ^ 2 * Complex.log z * deriv besselI1 z)
    (-(z ^ 2 / 4 * besselSecondSeries 0 (z ^ 2 / 4)))
    (-(z ^ 4 / 8 * besselSecondSeries 1 (z ^ 2 / 4)))
    (besselSecondPhysicalShift * z ^ 2 * deriv besselI1 z)
  simp only [norm_neg, norm_one, norm_mul, norm_div, norm_pow, norm_ofNat] at h
  have heq : z ^ 2 * deriv besselK1Canonical z = -1 + z * besselI1 z +
      z ^ 2 * Complex.log z * deriv besselI1 z + -(z ^ 2 / 4 * besselSecondSeries 0 (z ^ 2 / 4)) +
      -(z ^ 4 / 8 * besselSecondSeries 1 (z ^ 2 / 4)) +
      besselSecondPhysicalShift * z ^ 2 * deriv besselI1 z := by
    rw [bessel_match_K_deriv_times_z_sq hz]
    ring
  rw [← heq, norm_mul, norm_pow] at h
  dsimp [r, M, besselMatchSingularConstant] at *
  nlinarith [Real.pi_pos, norm_nonneg besselSecondPhysicalShift]

end RWZ
