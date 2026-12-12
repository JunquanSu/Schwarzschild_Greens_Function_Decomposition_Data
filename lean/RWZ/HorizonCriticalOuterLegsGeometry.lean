import RWZ.HorizonCriticalOuterLegsWindow

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

noncomputable def horizonCriticalOuterLegCutoff (a : ℝ) : ℝ := 2*(a+1)

theorem horizon_critical_outer_leg_disk {a R : ℝ} {s : ℂ}
    (ha : 0 ≤ a) (hR : horizonCriticalOuterLegCutoff a ≤ R)
    (hs : ‖s+(R:ℂ)‖ ≤ a) :
    1 ≤ R ∧ R/2 ≤ ‖s‖ ∧ s ≠ 0 ∧ |s.im| ≤ a := by
  have hR1 : 1 ≤ R := by unfold horizonCriticalOuterLegCutoff at hR; linarith
  have hnorm : R ≤ ‖s+(R:ℂ)‖+‖s‖ := by
    have hh := norm_sub_le (s+(R:ℂ)) s
    simpa only [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ R)] using hh
  have hn : R/2 ≤ ‖s‖ := by unfold horizonCriticalOuterLegCutoff at hR; linarith
  have him := (Complex.abs_im_le_norm (s+(R:ℂ))).trans hs
  exact ⟨hR1,hn,norm_pos_iff.mp (by linarith),by simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using him⟩

theorem horizon_critical_outer_leg_gap {R : ℝ} (hR : 1 ≤ R) :
    0 < 1/R ∧ 1/R ≤ 1 ∧ 0 < 1/Real.sqrt R ∧ 1/Real.sqrt R ≤ Real.pi ∧
      R*(1/Real.sqrt R)=Real.sqrt R := by
  have hRp : 0 < R := by linarith
  have hs : 0 < Real.sqrt R := Real.sqrt_pos.mpr hRp
  have hs1 : 1 ≤ Real.sqrt R := by simpa using Real.sqrt_le_sqrt hR
  refine ⟨by positivity,(div_le_one hRp).mpr hR,by positivity,?_,?_⟩
  · have hδ1 := (div_le_one hs).mpr hs1
    linarith [Real.two_le_pi]
  · rw [mul_one_div]
    exact (div_eq_iff hs.ne').mpr (by nlinarith [Real.sq_sqrt hRp.le])

theorem horizon_critical_outer_legs_actual_disk_mass
    (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a R α : ℝ) (s : ℂ), 0 ≤ a →
      horizonCriticalOuterLegCutoff a ≤ R → ‖s+(R:ℂ)‖ ≤ a →
      (α=0 ∨ α=Real.pi+1/Real.sqrt R) → ∀ T : ℝ,
      0 ≤ T → T ≤ Real.pi-1/Real.sqrt R →
      (∫ t in (0:ℝ)..T, ‖horizonCriticalOuterLegWeight p ell (1/R) α s t‖) ≤
        2*K/Real.sqrt R := by
  obtain ⟨K,hK,hb⟩ := horizon_critical_outer_leg_shifted_mass p ell hell
  refine ⟨K,hK,?_⟩
  intro a R α s ha hR hs hα T hT hTlen
  obtain ⟨hR1,hn,_,_⟩ := horizon_critical_outer_leg_disk ha hR hs
  obtain ⟨hh,hh1,hδ,hδπ,hid⟩ := horizon_critical_outer_leg_gap hR1
  apply (hb (1/R) (1/Real.sqrt R) α s hh hh1 hδ hδπ hα T hT hTlen).trans
  have hp := mul_le_mul_of_nonneg_right hn hδ.le
  apply (div_le_div_of_nonneg_left hK.le (mul_pos (by linarith) hδ) hp).trans_eq
  rw [show R/2*(1/Real.sqrt R)=Real.sqrt R/2 by rw [div_mul_eq_mul_div,hid]]
  ring

end RWZ
