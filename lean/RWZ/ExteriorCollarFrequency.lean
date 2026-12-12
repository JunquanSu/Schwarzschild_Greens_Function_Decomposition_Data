import RWZ.ExteriorCollarParameter

namespace RWZ.ExteriorCollar
open Set Filter Metric Complex

noncomputable def collarTilt (a R : ℝ) : ℝ := -2*(a+1)/R

theorem collar_tilt_control {a R : ℝ} (ha : 0 < a) (hR : 8*(a+1) ≤ R) :
    R > 0 ∧ collarTilt a R < 0 ∧ |collarTilt a R| ≤ 1/4 ∧
      0 < 1/R ∧ 1/R ≤ 1 := by
  have hR0 : 0 < R := by linarith
  have he : collarTilt a R < 0 := div_neg_of_neg_of_pos (by linarith) hR0
  refine ⟨hR0,he,?_,one_div_pos.mpr hR0,?_⟩
  · rw [abs_of_neg he]
    rw [show -collarTilt a R = 2*(a+1)/R by unfold collarTilt; ring]
    apply (div_le_iff₀ hR0).mpr
    linarith
  · exact (div_le_one hR0).mpr (by linarith)

/-- One fixed spatial ray works on the WHOLE fixed-width frequency
disk. Neither h nor eta varies with the frequency inside this disk. -/
theorem collar_disk_damping {a R sig : ℝ} {s : ℂ}
    (ha : 0 < a) (hR : 8*(a+1) ≤ R) (hsig : sig = 1 ∨ sig = -1)
    (hs : ‖s+(R:ℂ)‖ ≤ a) : 1 ≤ (damping s (collarTilt a R) sig).re := by
  obtain ⟨hR0,he,het,_,_⟩ := collar_tilt_control ha hR
  have hre := (Complex.abs_re_le_norm (s+(R:ℂ))).trans hs
  have him := (Complex.abs_im_le_norm (s+(R:ℂ))).trans hs
  simp only [Complex.add_re,Complex.ofReal_re,Complex.add_im,Complex.ofReal_im,add_zero] at hre him
  have hsr := (abs_le.mp hre).2
  have hsi : sig*s.im ≤ a := by
    rcases hsig with rfl|rfl
    · simpa using (abs_le.mp him).2
    · linarith [(abs_le.mp him).1]
  have hmul := mul_le_mul_of_nonpos_left hsr he.le
  have heR : collarTilt a R*R = -2*(a+1) := by unfold collarTilt; field_simp <;> ring
  have hea : -(1/4:ℝ) ≤ collarTilt a R := (abs_le.mp het).1
  have hprod := mul_le_mul_of_nonneg_right hea ha.le
  rw [damping,Complex.mul_re,speed_re,speed_im]
  nlinarith

theorem collar_disk_admissible {a R B sig : ℝ}
    (ha : 0 < a) (hR : 8*(a+1) ≤ R) (hB : farHeight ≤ B) (hsig : sig = 1 ∨ sig = -1) :
    RayAdmissible (1/R) B (collarTilt a R) sig := by
  obtain ⟨_,_,he,hh,hh1⟩ := collar_tilt_control ha hR
  exact ⟨by rwa [abs_of_pos hh],hB,he,hsig⟩

end RWZ.ExteriorCollar
