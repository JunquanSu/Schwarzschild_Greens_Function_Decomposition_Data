import RWZ.SpectralAxisBlockPrincipal

namespace RWZ.SpectralAxisBlock
open Set Complex MeasureTheory ActualFiniteSpectralContour SpectralContourCompletion SpectralResidueBlock
open scoped Interval

theorem point_in_rectangle {l r b t x y : ℝ} (hx : x∈uIcc l r) (hy : y∈uIcc b t) :
    point 1 x y∈uIcc l r ×ℂ uIcc b t := by
  change (point 1 x y).re∈uIcc l r ∧ (point 1 x y).im∈uIcc b t
  simpa only [(point_components 1 x y).1,(point_components 1 x y).2,one_mul] using And.intro hx hy

theorem right_congr_on_punctured {f g : ℂ→ℂ} {a : ℂ} (ha : a.re=0) {w b t : ℝ}
    (hw : 0<w) (hb : b<a.im) (ht : a.im<t)
    (he : ∀z∈uIcc 0 w ×ℂ uIcc b t,z≠a→f z=g z) :
    (RightIntegrable f w b t↔RightIntegrable g w b t) ∧ rightOpen f w b t=rightOpen g w b t := by
  have hB := interval_congr_on (show EqOn (fun x=>f (point 1 x b)) (fun x=>g (point 1 x b)) (uIcc 0 w) from
    fun x hx=>he _ (point_in_rectangle hx left_mem_uIcc) (sub_ne_zero.mp (horizontal_difference_ne_zero a hb.ne x)))
  have hT := interval_congr_on (show EqOn (fun x=>f (point 1 x t)) (fun x=>g (point 1 x t)) (uIcc 0 w) from
    fun x hx=>he _ (point_in_rectangle hx right_mem_uIcc) (sub_ne_zero.mp (horizontal_difference_ne_zero a ht.ne' x)))
  have hR := interval_congr_on (show EqOn (fun y=>f (point 1 w y)) (fun y=>g (point 1 w y)) (uIcc b t) from
    fun y hy=>he _ (point_in_rectangle right_mem_uIcc hy) (sub_ne_zero.mp (vertical_difference_ne_zero a (by rw [ha];exact hw.ne') y)))
  unfold RightIntegrable rightOpen
  rw [hB.1,hT.1,hR.1,hB.2,hT.2,hR.2]
  exact ⟨Iff.rfl,rfl⟩

theorem left_congr_on_punctured {f g : ℂ→ℂ} {a : ℂ} (ha : a.re=0) {w b t : ℝ}
    (hw : 0<w) (hb : b<a.im) (ht : a.im<t)
    (he : ∀z∈uIcc (-w) 0 ×ℂ uIcc b t,z≠a→f z=g z) :
    (LeftIntegrable f w b t↔LeftIntegrable g w b t) ∧ leftOpen f w b t=leftOpen g w b t := by
  have hB := interval_congr_on (show EqOn (fun x=>f (point 1 x b)) (fun x=>g (point 1 x b)) (uIcc (-w) 0) from
    fun x hx=>he _ (point_in_rectangle hx left_mem_uIcc) (sub_ne_zero.mp (horizontal_difference_ne_zero a hb.ne x)))
  have hT := interval_congr_on (show EqOn (fun x=>f (point 1 x t)) (fun x=>g (point 1 x t)) (uIcc (-w) 0) from
    fun x hx=>he _ (point_in_rectangle hx right_mem_uIcc) (sub_ne_zero.mp (horizontal_difference_ne_zero a ht.ne' x)))
  have hL := interval_congr_on (show EqOn (fun y=>f (point 1 (-w) y)) (fun y=>g (point 1 (-w) y)) (uIcc b t) from
    fun y hy=>he _ (point_in_rectangle left_mem_uIcc hy) (sub_ne_zero.mp (vertical_difference_ne_zero a (by rw [ha];linarith) y)))
  unfold LeftIntegrable leftOpen
  rw [hB.1,hT.1,hL.1,hB.2,hT.2,hL.2]
  exact ⟨Iff.rfl,rfl⟩

end RWZ.SpectralAxisBlock
