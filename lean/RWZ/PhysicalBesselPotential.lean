import RWZ.LambertLaurent
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace RWZ
open Real Complex Set Filter
open scoped Topology

/-- Actual local tortoise offset from the upper origin X=i*pi. -/
noncomputable def physicalOriginPhase (ρ : ℂ) : ℂ :=
  ρ + Complex.log (1-ρ)

theorem physical_origin_phase_zero : physicalOriginPhase 0 = 0 := by
  simp [physicalOriginPhase]

/-- A cubic remainder from the actual complex logarithm. -/
theorem physical_origin_phase_cubic (ρ : ℂ) (hρ : ‖ρ‖ ≤ 1/8) :
    ‖physicalOriginPhase ρ + ρ^2/2‖ ≤ ‖ρ‖^3 := by
  have hs : ‖-ρ‖ < 1 := by rw [norm_neg]; linarith
  have h := Complex.norm_log_sub_logTaylor_le 2 hs
  have hp : Complex.logTaylor 3 (-ρ) = -ρ-ρ^2/2 := by
    norm_num [Complex.logTaylor,Finset.sum_range_succ]
    ring
  rw [hp] at h
  have he : Complex.log (1+-ρ)-(-ρ-ρ^2/2) = physicalOriginPhase ρ+ρ^2/2 := by
    simp only [physicalOriginPhase,sub_eq_add_neg]
    ring
  rw [he,norm_neg] at h
  have hinv : (1-‖ρ‖)⁻¹ ≤ 3 := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/3)
      (show (1:ℝ)/3 ≤ 1-‖ρ‖ by linarith)
    norm_num only [one_div,inv_div,inv_one,div_one] at hh
    exact hh
  calc
    _ ≤ ‖ρ‖^3*(1-‖ρ‖)⁻¹/3 := by convert h using 1; norm_num
    _ ≤ ‖ρ‖^3*3/3 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinv (by positivity)) (by norm_num)
    _ = _ := by ring

theorem physical_origin_phase_bounds (ρ : ℂ) (hρ : ‖ρ‖ ≤ 1/8) :
    ‖ρ‖^2/4 ≤ ‖physicalOriginPhase ρ‖ ∧
    ‖physicalOriginPhase ρ‖ ≤ 3*‖ρ‖^2/4 := by
  have he := physical_origin_phase_cubic ρ hρ
  have hs : ‖ρ^2/2‖ = ‖ρ‖^2/2 := by simp [norm_div,norm_pow]
  have hu := norm_sub_le (physicalOriginPhase ρ+ρ^2/2) (ρ^2/2)
  rw [add_sub_cancel_right,hs] at hu
  have hl := norm_sub_le (physicalOriginPhase ρ+ρ^2/2) (physicalOriginPhase ρ)
  rw [add_sub_cancel_left,hs] at hl
  have hc : ‖ρ‖^3 ≤ ‖ρ‖^2/8 := by
    nlinarith [sq_nonneg ‖ρ‖]
  constructor <;> linarith

theorem physical_origin_phase_ne_zero (ρ : ℂ) (hρ : ‖ρ‖ ≤ 1/8) (hρ0 : ρ ≠ 0) :
    physicalOriginPhase ρ ≠ 0 := by
  have hb := (physical_origin_phase_bounds ρ hρ).1
  have hr := norm_pos_iff.mpr hρ0
  intro he
  rw [he,norm_zero] at hb
  nlinarith

theorem physical_origin_phase_derivative (ρ : ℂ) (hρ : ‖ρ‖ < 1) :
    HasDerivAt physicalOriginPhase (ρ/(ρ-1)) ρ := by
  have hs : 1-ρ ∈ Complex.slitPlane := by
    simpa only [sub_eq_add_neg] using
      Complex.mem_slitPlane_of_norm_lt_one (show ‖-ρ‖ < 1 by simpa)
  have hn : 1-ρ ≠ 0 := Complex.slitPlane_ne_zero hs
  have hn' : ρ-1 ≠ 0 := by
    intro he
    apply hn
    linear_combination -he
  have h := (hasDerivAt_id ρ).add (((hasDerivAt_const ρ (1:ℂ)).sub
    (hasDerivAt_id ρ)).clog hs)
  convert h using 1
  dsimp
  field_simp [hn,hn']
  ring

end RWZ
