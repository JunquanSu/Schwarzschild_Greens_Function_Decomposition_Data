import RWZ.BesselMatchSingular

/-! Actual two-row local state weights on the principal slit, derived from
explicit regular and singular scalar amplitudes, without a desired bound. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

noncomputable def besselMatchLocalConstant : ℝ :=
  1 + 3 * ‖besselMatchScale false‖ * besselMatchAmplitudeConstant +
    2 * ‖besselMatchScale true‖ * besselMatchSingularConstant

theorem bessel_match_local_constant_bounds :
    1 ≤ besselMatchLocalConstant ∧
    3 * ‖besselMatchScale false‖ * besselMatchAmplitudeConstant ≤ besselMatchLocalConstant ∧
    2 * ‖besselMatchScale true‖ * besselMatchSingularConstant ≤ besselMatchLocalConstant := by
  have hM := bessel_match_amplitude_constant_ge_one
  have hQ := bessel_match_singular_constant_ge_one
  have hp := norm_nonneg (besselMatchScale false)
  have hu := norm_nonneg (besselMatchScale true)
  have ha : 0 ≤ 3 * ‖besselMatchScale false‖ * besselMatchAmplitudeConstant := by positivity
  have hb : 0 ≤ 2 * ‖besselMatchScale true‖ * besselMatchSingularConstant := by positivity
  unfold besselMatchLocalConstant
  constructor
  · nlinarith only [ha, hb]
  constructor <;> nlinarith only [ha, hb]

theorem bessel_match_sqrt_norm {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ‖besselSecondSqrt z‖ = Real.sqrt ‖z‖ := by
  have hsq := bessel_bounds_sqrt_norm_sq hz
  have hs := Real.sq_sqrt (norm_nonneg z)
  have hp := Real.sqrt_nonneg ‖z‖
  have hn := norm_nonneg (besselSecondSqrt z)
  nlinarith

theorem bessel_match_first_norm (b : Bool) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ‖besselBoundsFirst b z‖ ≤ Real.sqrt ‖z‖ *
      (‖besselBoundsRaw b z‖ / (2 * ‖z‖) + ‖deriv (besselBoundsRaw b) z‖) := by
  calc
    _ ≤ ‖besselSecondSqrt z * (z⁻¹ / 2) * besselBoundsRaw b z‖ +
        ‖besselSecondSqrt z * deriv (besselBoundsRaw b) z‖ := norm_add_le _ _
    _ = _ := by
      simp only [norm_mul, norm_div, norm_inv, norm_ofNat, bessel_match_sqrt_norm hz]
      ring

/-- Actual local state estimates; both singular derivative and regular powers
are explicit. No matching or perturbation estimate is a hypothesis. -/
theorem bessel_match_actual_local_rows {z : ℂ} (hz : z ∈ Complex.slitPlane) (hr : ‖z‖ ≤ 1) :
    ‖besselMatchColumn false z‖ ≤ besselMatchLocalConstant * (‖z‖ * Real.sqrt ‖z‖) ∧
    ‖deriv (besselMatchColumn false) z‖ ≤ besselMatchLocalConstant * Real.sqrt ‖z‖ ∧
    Real.sqrt ‖z‖ * ‖besselMatchColumn true z‖ ≤ besselMatchLocalConstant ∧
    (‖z‖ * Real.sqrt ‖z‖) * ‖deriv (besselMatchColumn true) z‖ ≤ besselMatchLocalConstant := by
  let r := ‖z‖
  let s := Real.sqrt r
  let M := besselMatchAmplitudeConstant
  let Q := besselMatchSingularConstant
  let B := besselMatchLocalConstant
  have hr0 : 0 < r := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hz)
  have hs0 : 0 < s := Real.sqrt_pos.2 hr0
  have hs2 : s ^ 2 = r := Real.sq_sqrt hr0.le
  have hM : 0 ≤ M := le_trans (by norm_num) bessel_match_amplitude_constant_ge_one
  have hQ : 0 ≤ Q := le_trans (by norm_num) bessel_match_singular_constant_ge_one
  have hp := norm_nonneg (besselMatchScale false)
  have hu := norm_nonneg (besselMatchScale true)
  have hPB : 3 * ‖besselMatchScale false‖ * M ≤ B := bessel_match_local_constant_bounds.2.1
  have hUB : 2 * ‖besselMatchScale true‖ * Q ≤ B := bessel_match_local_constant_bounds.2.2
  have hI := bessel_match_regular_raw_nearzero hr
  have hK := bessel_match_K_value_nearzero hz hr
  have hKD := bessel_match_K_deriv_nearzero hz hr
  have hPval : ‖besselMatchColumn false z‖ = ‖besselMatchScale false‖ * s * ‖besselI1 z‖ := by
    rw [bessel_match_column_eq]
    simp only [besselBoundsState, besselBoundsRaw, Bool.false_eq_true, if_false, norm_mul,
      bessel_match_sqrt_norm hz, mul_assoc]
    rfl
  have hUval : ‖besselMatchColumn true z‖ = ‖besselMatchScale true‖ * s * ‖besselK1Canonical z‖ := by
    rw [bessel_match_column_eq]
    simp only [besselBoundsState, besselBoundsRaw, if_true, norm_mul, bessel_match_sqrt_norm hz, mul_assoc]
    rfl
  have hPfirst := bessel_match_first_norm false hz
  have hUfirst := bessel_match_first_norm true hz
  change ‖besselBoundsFirst false z‖ ≤ s * (‖besselI1 z‖ / (2 * r) + ‖deriv besselI1 z‖) at hPfirst
  change ‖besselBoundsFirst true z‖ ≤ s * (‖besselK1Canonical z‖ / (2 * r) + ‖deriv besselK1Canonical z‖) at hUfirst
  have hPD : ‖deriv (besselMatchColumn false) z‖ ≤ ‖besselMatchScale false‖ * (3 * M * s) := by
    have hquot : ‖besselI1 z‖ / (2 * r) ≤ M / 2 := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * r)).2
      nlinarith [hI.1]
    have hh : ‖besselBoundsFirst false z‖ ≤ 3 * M * s := by
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add hquot hI.2) hs0.le]
    rw [bessel_match_column_deriv false hz, norm_mul]
    exact mul_le_mul_of_nonneg_left hh hp
  have hUD : (r * s) * ‖deriv (besselMatchColumn true) z‖ ≤ 2 * ‖besselMatchScale true‖ * Q := by
    have hhh : (r * s) * ‖besselBoundsFirst true z‖ ≤ 2 * Q := by
      have hh := mul_le_mul_of_nonneg_left hUfirst (mul_pos hr0 hs0).le
      have hfrac : r ^ 2 * (‖besselK1Canonical z‖ / (2 * r)) = r * ‖besselK1Canonical z‖ / 2 := by field_simp; ring
      have heq : (r * s) * (s * (‖besselK1Canonical z‖ / (2 * r) + ‖deriv besselK1Canonical z‖)) =
          r ^ 2 * (‖besselK1Canonical z‖ / (2 * r)) + r ^ 2 * ‖deriv besselK1Canonical z‖ := by
        calc
          _ = r * s ^ 2 * (‖besselK1Canonical z‖ / (2 * r) + ‖deriv besselK1Canonical z‖) := by ring
          _ = _ := by rw [hs2]; ring
      rw [heq, hfrac] at hh
      change r * ‖besselK1Canonical z‖ ≤ Q at hK
      change r ^ 2 * ‖deriv besselK1Canonical z‖ ≤ Q at hKD
      nlinarith only [hh, hK, hKD, hQ]
    rw [bessel_match_column_deriv true hz, norm_mul]
    have hh := mul_le_mul_of_nonneg_left hhh hu
    nlinarith only [hh]
  change ‖besselMatchColumn false z‖ ≤ B * (r * s) ∧
    ‖deriv (besselMatchColumn false) z‖ ≤ B * s ∧
    s * ‖besselMatchColumn true z‖ ≤ B ∧
    (r * s) * ‖deriv (besselMatchColumn true) z‖ ≤ B
  constructor
  · rw [hPval]
    have hh := mul_le_mul_of_nonneg_left hI.1 (mul_nonneg hp hs0.le)
    have hcoef : ‖besselMatchScale false‖ * M ≤ B := by nlinarith [mul_nonneg hp hM]
    have hc := mul_le_mul_of_nonneg_right hcoef (mul_pos hr0 hs0).le
    nlinarith only [hh, hc]
  constructor
  · have hh := mul_le_mul_of_nonneg_right hPB hs0.le
    nlinarith only [hPD, hh]
  constructor
  · rw [hUval]
    have hh := mul_le_mul_of_nonneg_left hK hu
    have heq : s * (‖besselMatchScale true‖ * s * ‖besselK1Canonical z‖) =
        ‖besselMatchScale true‖ * (r * ‖besselK1Canonical z‖) := by
      calc
        _ = ‖besselMatchScale true‖ * s ^ 2 * ‖besselK1Canonical z‖ := by ring
        _ = _ := by rw [hs2]; ring
    rw [heq]
    have hcoef : ‖besselMatchScale true‖ * Q ≤ B := by nlinarith [mul_nonneg hu hQ]
    exact hh.trans hcoef
  · exact hUD.trans hUB

end RWZ
