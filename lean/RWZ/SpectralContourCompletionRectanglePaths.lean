import RWZ.SpectralContourCompletionRectangleRegularity

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory ExteriorJost ActualFiniteSpectralContour
open scoped Topology Interval

theorem rectangle_bottom_geometry (n : ℕ) {σ : ℝ} (hσ : σ=1 ∨ σ= -1)
    {x : ℝ} (hx : x∈Icc 0 (goodRadius n)) :
    (point σ x (-goodRadius n)).im≤0 ∧ 0≤σ*(point σ x (-goodRadius n)).re ∧
      (|(point σ x (-goodRadius n)).re|=goodRadius n ∨
        (point σ x (-goodRadius n)).im= -goodRadius n) := by
  rw [(point_components σ x (-goodRadius n)).1,(point_components σ x (-goodRadius n)).2]
  refine ⟨neg_nonpos.mpr (good_radius_positive n).le,?_,Or.inr rfl⟩
  rcases hσ with rfl|rfl <;> simpa using hx.1

theorem rectangle_vertical_geometry (n : ℕ) {σ : ℝ} (hσ : σ=1 ∨ σ= -1)
    {y : ℝ} (hy : y∈Icc (-goodRadius n) 0) :
    (point σ (goodRadius n) y).im≤0 ∧ 0≤σ*(point σ (goodRadius n) y).re ∧
      (|(point σ (goodRadius n) y).re|=goodRadius n ∨
        (point σ (goodRadius n) y).im= -goodRadius n) := by
  rw [(point_components σ (goodRadius n) y).1,(point_components σ (goodRadius n) y).2]
  refine ⟨hy.2,?_,Or.inl ?_⟩
  · rcases hσ with rfl|rfl <;> simpa using (good_radius_positive n).le
  · rcases hσ with rfl|rfl <;> simp [abs_of_pos (good_radius_positive n)]

/-- Genuine actual path data on BOTH rectangular half-bank sides.
All Bochner integrability and the Fourier-weighted envelope are derived
from physical inputs; no path-bound or integrability premise is supplied. -/
theorem rectangle_actual_path_data (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ∃ (C A : ℝ),0<C ∧ 1≤A ∧ ∀ (n : ℕ),A≤goodRadius n →
      ∀ (σ : ℝ),(σ=1 ∨ σ= -1) → ∀ T X Y : ℝ,
      IntervalIntegrable (fun x => integrand p ell hell σ T X Y (point σ x (-goodRadius n))) volume 0 (goodRadius n) ∧
      IntervalIntegrable (fun y => integrand p ell hell σ T X Y (point σ (goodRadius n) y)) volume (-goodRadius n) 0 ∧
      (∀ x∈Icc 0 (goodRadius n),‖integrand p ell hell σ T X Y (point σ x (-goodRadius n))‖≤
        C/goodRadius n*Real.exp (-((T-(|X|+|Y|))*goodRadius n))) ∧
      (∀ y∈Icc (-goodRadius n) 0,‖integrand p ell hell σ T X Y (point σ (goodRadius n) y)‖≤
        C/goodRadius n*Real.exp ((T-(|X|+|Y|))*y)) := by
  obtain ⟨C,Ab,hC,hAb,hbound⟩ := rectangle_weighted_envelope p ell hell
  obtain ⟨Aa,hAa,hana⟩ := rectangle_actual_analytic p ell hell
  refine ⟨C,max Ab Aa,hC,hAb.trans (le_max_left _ _),?_⟩
  intro n hlarge σ hσ T X Y
  have hb : Ab≤goodRadius n := (le_max_left _ _).trans hlarge
  have ha : Aa≤goodRadius n := (le_max_right _ _).trans hlarge
  have hR := good_radius_positive n
  have hB : IntervalIntegrable (fun x => integrand p ell hell σ T X Y (point σ x (-goodRadius n))) volume 0 (goodRadius n) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hR.le
    intro x hx
    have hg := rectangle_bottom_geometry n hσ hx
    exact ((hana n σ _ hσ hg.1 hg.2.1 hg.2.2 ha T X Y).continuousAt.comp
      (f:=fun x : ℝ => point σ x (-goodRadius n))
      (by unfold point;fun_prop : ContinuousAt (fun x : ℝ => point σ x (-goodRadius n)) x)).continuousWithinAt
  have hV : IntervalIntegrable (fun y => integrand p ell hell σ T X Y (point σ (goodRadius n) y)) volume (-goodRadius n) 0 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by linarith : -goodRadius n≤0)
    intro y hy
    have hg := rectangle_vertical_geometry n hσ hy
    exact ((hana n σ _ hσ hg.1 hg.2.1 hg.2.2 ha T X Y).continuousAt.comp
      (f:=fun y : ℝ => point σ (goodRadius n) y)
      (by unfold point;fun_prop : ContinuousAt (fun y : ℝ => point σ (goodRadius n) y) y)).continuousWithinAt
  refine ⟨hB,hV,?_,?_⟩
  · intro x hx
    have hg := rectangle_bottom_geometry n hσ hx
    have hh := hbound n σ _ hσ hg.1 hg.2.1 hg.2.2 hb T X Y
    simpa only [(point_components σ x (-goodRadius n)).2,abs_neg,abs_of_pos hR] using hh
  · intro y hy
    have hg := rectangle_vertical_geometry n hσ hy
    have hh := hbound n σ _ hσ hg.1 hg.2.1 hg.2.2 hb T X Y
    rw [(point_components σ (goodRadius n) y).2,abs_of_nonpos hy.2] at hh
    convert hh using 1; ring

end RWZ.SpectralContourCompletion
