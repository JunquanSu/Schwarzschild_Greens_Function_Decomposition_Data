import RWZ.SpectralContourCompletionLeftFiniteRemoval
import RWZ.SpectralContourCompletionPoleBoxAlgebra

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour
open scoped Topology Interval BigOperators

theorem left_rectangle_edge_congr {f g : ℂ→ℂ} {l r b t : ℝ}
    (hB : ∀x : ℝ,f (point 1 x b)=g (point 1 x b))
    (hT : ∀x : ℝ,f (point 1 x t)=g (point 1 x t))
    (hR : ∀y : ℝ,f (point 1 r y)=g (point 1 r y))
    (hL : ∀y : ℝ,f (point 1 l y)=g (point 1 l y)) :
    (RectangleIntegrable f l r b t ↔ RectangleIntegrable g l r b t) ∧
      rectangleBoundary f l r b t=rectangleBoundary g l r b t := by
  unfold RectangleIntegrable rectangleBoundary
  simp_rw [hB,hT,hR,hL]
  exact ⟨trivial,trivial⟩

theorem left_rectangle_congr_off_centers (s : Finset ℕ) (a : ℕ→ℂ)
    {f g : ℂ→ℂ} {l r b t : ℝ}
    (hin : ∀N∈s,l<(a N).re ∧ (a N).re<r ∧ b<(a N).im ∧ (a N).im<t)
    (he : ∀z : ℂ,z∉s.image a → f z=g z) :
    (RectangleIntegrable f l r b t ↔ RectangleIntegrable g l r b t) ∧
      rectangleBoundary f l r b t=rectangleBoundary g l r b t := by
  classical
  apply left_rectangle_edge_congr
  · intro x
    apply he
    rintro hz
    obtain ⟨N,hN,heq⟩ := Finset.mem_image.mp hz
    exact sub_ne_zero.mp (horizontal_difference_ne_zero (a N) (hin N hN).2.2.1.ne x) heq.symm
  · intro x
    apply he
    rintro hz
    obtain ⟨N,hN,heq⟩ := Finset.mem_image.mp hz
    exact sub_ne_zero.mp (horizontal_difference_ne_zero (a N) (hin N hN).2.2.2.ne' x) heq.symm
  · intro y
    apply he
    rintro hz
    obtain ⟨N,hN,heq⟩ := Finset.mem_image.mp hz
    exact sub_ne_zero.mp (vertical_difference_ne_zero (a N) (hin N hN).2.1.ne' y) heq.symm
  · intro y
    apply he
    rintro hz
    obtain ⟨N,hN,heq⟩ := Finset.mem_image.mp hz
    exact sub_ne_zero.mp (vertical_difference_ne_zero (a N) (hin N hN).1.ne y) heq.symm

theorem left_rectangle_simple_sum (s : Finset ℕ) (a : ℕ→ℂ) (rN : ℕ→ℂ)
    {l r b t : ℝ} (hin : ∀N∈s,l<(a N).re ∧ (a N).re<r ∧ b<(a N).im ∧ (a N).im<t) :
    RectangleIntegrable (fun z=>∑N∈s,rN N/(z-a N)) l r b t ∧
      rectangleBoundary (fun z=>∑N∈s,rN N/(z-a N)) l r b t=(2*Real.pi:ℂ)*I*∑N∈s,rN N := by
  have hI (N : ℕ) (hN : N∈s) : RectangleIntegrable (fun z=>rN N/(z-a N)) l r b t := by
    have hh := hin N hN
    simpa only [div_eq_mul_inv] using
      rectangle_integrable_const_mul (rectangle_inverse (a N) hh.1 hh.2.1 hh.2.2.1 hh.2.2.2).1 (rN N)
  refine ⟨rectangle_integrable_sum s _ hI,?_⟩
  rw [rectangle_boundary_sum s _ hI,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro N hN
  have hh := hin N hN
  simp only [div_eq_mul_inv]
  rw [rectangle_boundary_const_mul,(rectangle_inverse (a N) hh.1 hh.2.1 hh.2.2.1 hh.2.2.2).2]
  ring

end RWZ.SpectralContourCompletion
