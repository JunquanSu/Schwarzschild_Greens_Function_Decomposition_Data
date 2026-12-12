import RWZ.HorizonPeriod

/-! Separation of the actual horizon Floquet multipliers on the common
circles. This does not assume a spectral matching or projector norm bound. -/
namespace RWZ
open Real Complex

noncomputable def horizonMonodromyDifference (k : ℂ) : ℂ :=
  Complex.exp (-(2*π:ℂ)*k)-Complex.exp ((2*π:ℂ)*k)

theorem horizon_monodromy_difference_norm (k : ℂ) :
    ‖horizonMonodromyDifference k‖ =
      Real.exp (2*π*k.re)*‖1-Complex.exp (-(4*π:ℂ)*k)‖ := by
  have he : horizonMonodromyDifference k =
      Complex.exp ((2*π:ℂ)*k)*(Complex.exp (-(4*π:ℂ)*k)-1) := by
    unfold horizonMonodromyDifference
    rw [mul_sub,←Complex.exp_add,mul_one]
    congr 2
    ring
  rw [he,norm_mul,Complex.norm_exp,norm_sub_rev]
  congr 2
  simp

theorem horizon_monodromy_difference_neg (k : ℂ) :
    horizonMonodromyDifference (-k) = -horizonMonodromyDifference k := by
  simp only [horizonMonodromyDifference,mul_neg,neg_neg]
  ring

theorem horizon_monodromy_gap_far {k : ℂ} (hk : Real.log 2/(4*π) ≤ k.re) :
    (1/2)*Real.exp (2*π*k.re) ≤ ‖horizonMonodromyDifference k‖ := by
  have hl : Real.log 2 ≤ 4*π*k.re := by
    simpa only [mul_comm] using (div_le_iff₀ (by positivity : (0:ℝ)<4*π)).mp hk
  have hex : Real.exp (-4*π*k.re) ≤ 1/2 := by
    calc
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]; norm_num
  have hn : ‖Complex.exp (-(4*π:ℂ)*k)‖ ≤ 1/2 := by
    simpa [Complex.norm_exp] using hex
  have ht := norm_sub_norm_le (1:ℂ) (Complex.exp (-(4*π:ℂ)*k))
  norm_num only [norm_one] at ht
  rw [horizon_monodromy_difference_norm]
  nlinarith [Real.exp_pos (2*π*k.re)]

theorem horizon_monodromy_gap_near (n : ℕ) (u b U : ℝ)
    (hu : 0 ≤ u) (hb : 0 ≤ b) (hU : 0 ≤ U) (huU : u ≤ U)
    (hcircle : u^2+b^2=(goodRadius n)^2)
    (hlarge : 48*π*U^2 ≤ goodRadius n) :
    (1/2)*Real.exp (2*π*u) ≤ ‖horizonMonodromyDifference ((u:ℂ)-Complex.I*b)‖ := by
  have hcos := good_circle_cos_small n u b U hu hb hU huU hcircle hlarge
  have he0 : 0 ≤ Real.exp (-4*π*u) := (Real.exp_pos _).le
  have he1 : Real.exp (-4*π*u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [pi_pos])
  have hc := mul_le_mul_of_nonneg_left (abs_le.mp hcos).2 he0
  have hre : (1-Complex.exp (-(4*π:ℂ)*((u:ℂ)-Complex.I*b))).re =
      1-Real.exp (-4*π*u)*Real.cos (4*π*b) := by
    simp [Complex.exp_re,Complex.mul_re,Complex.mul_im,Real.cos_neg]
  have hn := Complex.re_le_norm (1-Complex.exp (-(4*π:ℂ)*((u:ℂ)-Complex.I*b)))
  rw [hre] at hn
  rw [horizon_monodromy_difference_norm]
  have hk : (((u:ℂ)-Complex.I*b)).re = u := by simp
  rw [hk]
  nlinarith [Real.exp_pos (2*π*u)]

theorem horizon_monodromy_gap_right_lower (n : ℕ) (u b : ℝ)
    (hu : 0 ≤ u) (hb : 0 ≤ b)
    (hcircle : u^2+b^2=(goodRadius n)^2)
    (hlarge : 48*π*(Real.log 2/(4*π))^2 ≤ goodRadius n) :
    (1/2)*Real.exp (2*π*u) ≤ ‖horizonMonodromyDifference ((u:ℂ)-Complex.I*b)‖ := by
  by_cases hU : Real.log 2/(4*π) ≤ u
  · have hk : (((u:ℂ)-Complex.I*b)).re = u := by simp
    have ht := horizon_monodromy_gap_far (k := (u:ℂ)-Complex.I*b) (by rw [hk]; exact hU)
    simpa only [hk] using ht
  · exact horizon_monodromy_gap_near n u b (Real.log 2/(4*π)) hu hb
      (div_nonneg (Real.log_nonneg (by norm_num)) (by positivity))
      (le_of_not_ge hU) hcircle hlarge

theorem horizon_monodromy_gap_nonzero (n : ℕ) (u b : ℝ)
    (hu : 0 ≤ u) (hb : 0 ≤ b)
    (hcircle : u^2+b^2=(goodRadius n)^2)
    (hlarge : 48*π*(Real.log 2/(4*π))^2 ≤ goodRadius n) :
    horizonMonodromyDifference ((u:ℂ)-Complex.I*b) ≠ 0 := by
  apply norm_pos_iff.mp
  exact lt_of_lt_of_le (mul_pos (by norm_num) (Real.exp_pos _))
    (horizon_monodromy_gap_right_lower n u b hu hb hcircle hlarge)

theorem horizon_monodromy_control_resonance : horizonMonodromyDifference 0 = 0 := by
  simp [horizonMonodromyDifference]

end RWZ
