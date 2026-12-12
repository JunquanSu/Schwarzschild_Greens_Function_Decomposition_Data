import RWZ.SpectralContourCompletionPoleBoxAlgebra

namespace RWZ.SpectralResidueBlock
open Set Complex MeasureTheory ActualFiniteSpectralContour SpectralContourCompletion
open scoped Interval

theorem interval_congr_on {f g : ℝ→ℂ} {l r : ℝ} (he : EqOn f g (uIcc l r)) :
    (IntervalIntegrable f volume l r ↔ IntervalIntegrable g volume l r) ∧
      (∫x in l..r,f x)=(∫x in l..r,g x) := by
  have hae : f=ᵐ[volume.restrict (uIoc l r)] g := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    exact he (uIoc_subset_uIcc hx)
  exact ⟨⟨fun h=>h.congr hae,fun h=>h.congr hae.symm⟩,intervalIntegral.integral_congr he⟩

/-- Only equality on the actual boundary rectangle is required. Values
outside it and the arbitrary pole-center value never enter these edges. -/
theorem rectangle_congr_on_punctured {f g : ℂ→ℂ} {a : ℂ} {l r b t : ℝ}
    (hl : l<a.re) (hr : a.re<r) (hb : b<a.im) (ht : a.im<t)
    (he : ∀z∈uIcc l r ×ℂ uIcc b t,z≠a→f z=g z) :
    (RectangleIntegrable f l r b t ↔ RectangleIntegrable g l r b t) ∧
      rectangleBoundary f l r b t=rectangleBoundary g l r b t := by
  have hmem (x y : ℝ) (hx : x∈uIcc l r) (hy : y∈uIcc b t) :
      point 1 x y∈uIcc l r ×ℂ uIcc b t := by
    change (point 1 x y).re∈uIcc l r ∧ (point 1 x y).im∈uIcc b t
    simpa only [(point_components 1 x y).1,(point_components 1 x y).2,one_mul] using And.intro hx hy
  have hB := interval_congr_on (show EqOn (fun x=>f (point 1 x b)) (fun x=>g (point 1 x b)) (uIcc l r) from
    fun x hx=>he _ (hmem x b hx left_mem_uIcc) (sub_ne_zero.mp (horizontal_difference_ne_zero a hb.ne x)))
  have hT := interval_congr_on (show EqOn (fun x=>f (point 1 x t)) (fun x=>g (point 1 x t)) (uIcc l r) from
    fun x hx=>he _ (hmem x t hx right_mem_uIcc) (sub_ne_zero.mp (horizontal_difference_ne_zero a ht.ne' x)))
  have hR := interval_congr_on (show EqOn (fun y=>f (point 1 r y)) (fun y=>g (point 1 r y)) (uIcc b t) from
    fun y hy=>he _ (hmem r y right_mem_uIcc hy) (sub_ne_zero.mp (vertical_difference_ne_zero a hr.ne' y)))
  have hL := interval_congr_on (show EqOn (fun y=>f (point 1 l y)) (fun y=>g (point 1 l y)) (uIcc b t) from
    fun y hy=>he _ (hmem l y left_mem_uIcc hy) (sub_ne_zero.mp (vertical_difference_ne_zero a hl.ne y)))
  unfold RectangleIntegrable rectangleBoundary
  rw [hB.1,hT.1,hR.1,hL.1,hB.2,hT.2,hR.2,hL.2]
  exact ⟨Iff.rfl,rfl⟩

end RWZ.SpectralResidueBlock
