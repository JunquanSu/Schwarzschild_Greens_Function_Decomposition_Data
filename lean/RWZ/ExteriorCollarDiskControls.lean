import RWZ.ExteriorCollarDescentBounds

namespace RWZ.ExteriorCollar
open Set Filter Metric Complex

theorem collar_disk_frequency_control {a R : ℝ} {s : ℂ}
    (ha : 0 < a) (hR : 8*(a+1) ≤ R) (hs : ‖s+(R:ℂ)‖ ≤ a) :
    1 ≤ ‖s‖ ∧ s ≠ 0 ∧ |s.im| ≤ a ∧ -s.re/R ≤ 2 ∧ (1/2:ℝ) ≤ ‖s‖*(1/R) := by
  have hR0 : 0 < R := (collar_tilt_control ha hR).1
  have hre := (Complex.abs_re_le_norm (s+(R:ℂ))).trans hs
  have him := (Complex.abs_im_le_norm (s+(R:ℂ))).trans hs
  simp only [Complex.add_re,Complex.ofReal_re,Complex.add_im,Complex.ofReal_im,add_zero] at hre him
  have hres := (abs_le.mp hre).1
  have hres' := (abs_le.mp hre).2
  have hn : -s.re ≤ ‖s‖ := (neg_le_abs s.re).trans (Complex.abs_re_le_norm s)
  have hn1 : 1 ≤ ‖s‖ := by linarith
  refine ⟨hn1,?_,him,?_,?_⟩
  · exact norm_pos_iff.mp (by linarith)
  · apply (div_le_iff₀ hR0).mpr
    linarith
  · rw [mul_one_div]
    apply (le_div_iff₀ hR0).mpr
    linarith

theorem collar_disk_mass_ratio {a R B C : ℝ} {s : ℂ}
    (ha : 0 < a) (hR : 8*(a+1) ≤ R) (hs : ‖s+(R:ℂ)‖ ≤ a)
    (hB : farHeight < B) (hC : 0 ≤ C) :
    C/(‖s‖*B) ≤ C ∧ C/(‖s‖*(1/R)) ≤ 2*C := by
  obtain ⟨hn,_,_,_,hh⟩ := collar_disk_frequency_control ha hR hs
  have hB1 : 1 ≤ B := by linarith [far_height_large]
  constructor
  · have hp : 1 ≤ ‖s‖*B := by nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hB1)]
    exact (div_le_iff₀ (by linarith : 0 < ‖s‖*B)).mpr (le_mul_of_one_le_right hC hp)
  · apply (div_le_iff₀ (by linarith : 0 < ‖s‖*(1/R))).mpr
    have hb := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*C)
    nlinarith

theorem collar_phase_bound {a R B sig : ℝ} {s : ℂ}
    (ha : 0 < a) (hR : 8*(a+1) ≤ R) (hs : ‖s+(R:ℂ)‖ ≤ a)
    (hB : farHeight < B) (hsig : sig = 1 ∨ sig = -1) :
    ‖Complex.exp (-s*base (1/R) B sig)‖ ≤ Real.exp (2+a*B) := by
  obtain ⟨_,_,him,hre,_⟩ := collar_disk_frequency_control ha hR hs
  have hB0 : 0 ≤ B := by linarith [far_height_large]
  have hsigi : sig*s.im ≤ a := by
    rcases hsig with rfl|rfl
    · simpa using (abs_le.mp him).2
    · linarith [(abs_le.mp him).1]
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have himB := mul_le_mul_of_nonneg_right hsigi hB0
  have he (h : ℝ) : (-s*base h B sig).re = -s.re*h+sig*s.im*B := by
    simp [base,Complex.mul_re,Complex.mul_im]
    ring
  rw [he]
  have hr : -s.re*(1/R) ≤ 2 := by simpa only [div_eq_mul_inv,one_mul] using hre
  nlinarith

theorem descent_k_real_bound {sig : ℝ} (hsig : sig = 1 ∨ sig = -1) (s : ℂ) :
    |(descentK s sig).re| = |s.im| := by
  rcases hsig with rfl|rfl <;> simp [descentK,ExteriorJost.speed,Complex.mul_re,Complex.mul_im]

end RWZ.ExteriorCollar
