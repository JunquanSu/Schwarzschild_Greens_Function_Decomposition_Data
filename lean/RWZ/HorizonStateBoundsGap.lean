import RWZ.HorizonFloquet
import RWZ.HorizonMonodromyGap

namespace RWZ
open Real Complex

theorem horizon_state_bounds_difference_conj (k : ℂ) :
    horizonMonodromyDifference ((starRingEnd ℂ) k) =
      (starRingEnd ℂ) (horizonMonodromyDifference k) := by
  simp only [horizonMonodromyDifference,map_sub,←Complex.exp_conj,map_mul,map_neg]
  rw [show (starRingEnd ℂ) (2:ℂ) = 2 from Complex.conj_ofReal 2]
  simp

theorem horizon_state_bounds_difference_symmetry (k : ℂ) :
    ‖horizonMonodromyDifference (-((starRingEnd ℂ) k))‖ = ‖horizonMonodromyDifference k‖ := by
  rw [horizon_monodromy_difference_neg,horizon_state_bounds_difference_conj,norm_neg,Complex.norm_conj]

theorem horizon_state_bounds_gap_dictionary (s : ℂ) :
    ‖horizonFloquetMultiplier s-horizonFloquetMultiplier (-s)‖ =
      ‖horizonMonodromyDifference (Complex.I*s)‖ := by
  rw [norm_sub_rev]
  unfold horizonFloquetMultiplier horizonMonodromyDifference
  congr 2 <;> congr 1 <;> ring

/-- Both signs of Im(s) are covered. This is an exact physical multiplier
gap on shifted circles, not an incidence-model or state-bound premise. -/
theorem horizon_state_bounds_multiplier_gap (n : ℕ) (s : ℂ)
    (hs : ‖s‖ = goodRadius n) (hre : s.re ≤ 0)
    (hlarge : 48*Real.pi*(Real.log 2/(4*Real.pi))^2 ≤ goodRadius n) :
    (1/2)*Real.exp (2*Real.pi*|s.im|) ≤
      ‖horizonFloquetMultiplier s-horizonFloquetMultiplier (-s)‖ := by
  have hc : |s.im|^2+(-s.re)^2 = (goodRadius n)^2 := by
    have h := Complex.sq_norm s
    rw [Complex.normSq_apply] at h
    rw [hs] at h
    nlinarith [sq_abs s.im]
  have hg := horizon_monodromy_gap_right_lower n |s.im| (-s.re) (abs_nonneg _) (neg_nonneg.mpr hre) hc hlarge
  rw [horizon_state_bounds_gap_dictionary]
  by_cases hi : s.im ≤ 0
  · have hk : ((|s.im|:ℝ):ℂ)-Complex.I*((-s.re:ℝ):ℂ) = Complex.I*s := by
      rw [abs_of_nonpos hi]
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    rwa [hk] at hg
  · have hk : ((|s.im|:ℝ):ℂ)-Complex.I*((-s.re:ℝ):ℂ) = -((starRingEnd ℂ) (Complex.I*s)) := by
      rw [abs_of_nonneg (le_of_not_ge hi)]
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    rw [hk,horizon_state_bounds_difference_symmetry] at hg
    exact hg

theorem horizon_state_bounds_multiplier_gap_nonzero (n : ℕ) (s : ℂ)
    (hs : ‖s‖ = goodRadius n) (hre : s.re ≤ 0)
    (hlarge : 48*Real.pi*(Real.log 2/(4*Real.pi))^2 ≤ goodRadius n) :
    horizonFloquetMultiplier s-horizonFloquetMultiplier (-s) ≠ 0 := by
  apply norm_pos_iff.mp
  exact (mul_pos (by norm_num) (Real.exp_pos _)).trans_le
    (horizon_state_bounds_multiplier_gap n s hs hre hlarge)

theorem horizon_state_bounds_multiplier_norm (s : ℂ) :
    ‖horizonFloquetMultiplier (-s)‖ ≤ Real.exp (2*Real.pi*|s.im|) := by
  rw [horizonFloquetMultiplier,Complex.norm_exp]
  have he : (2*(Real.pi:ℂ)*Complex.I*(-s)).re = 2*Real.pi*s.im := by
    simp [Complex.mul_re,Complex.mul_im]
  rw [he]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self s.im) (by positivity))

end RWZ
