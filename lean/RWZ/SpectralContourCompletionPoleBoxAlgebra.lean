import RWZ.SpectralContourCompletionPoleBoxHigher

namespace RWZ.SpectralContourCompletion
open Set Filter Metric Complex MeasureTheory ActualFiniteSpectralContour Finset
open scoped Topology Interval BigOperators

theorem rectangle_positive_power (a : ℂ) (n : ℕ) (hn : 0<n) {l r b t : ℝ}
    (hl : l<a.re) (hr : a.re<r) (hb : b<a.im) (ht : a.im<t) :
    RectangleIntegrable (fun z => ((z-a)⁻¹)^n) l r b t ∧
      rectangleBoundary (fun z => ((z-a)⁻¹)^n) l r b t=
        if n=1 then (2*Real.pi:ℂ)*I else 0 := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => simpa using rectangle_inverse a hl hr hb ht
    | succ n => simpa [Nat.succ_eq_add_one,Nat.add_assoc] using rectangle_higher_power a n hl hr hb ht

theorem rectangle_integrable_add {f g : ℂ→ℂ} {l r b t : ℝ}
    (hf : RectangleIntegrable f l r b t) (hg : RectangleIntegrable g l r b t) :
    RectangleIntegrable (fun z => f z+g z) l r b t :=
  ⟨hf.1.add hg.1,hf.2.1.add hg.2.1,hf.2.2.1.add hg.2.2.1,hf.2.2.2.add hg.2.2.2⟩

theorem rectangle_integrable_const_mul {f : ℂ→ℂ} {l r b t : ℝ}
    (hf : RectangleIntegrable f l r b t) (c : ℂ) :
    RectangleIntegrable (fun z => c*f z) l r b t :=
  ⟨hf.1.const_mul c,hf.2.1.const_mul c,hf.2.2.1.const_mul c,hf.2.2.2.const_mul c⟩

theorem rectangle_boundary_add {f g : ℂ→ℂ} {l r b t : ℝ}
    (hf : RectangleIntegrable f l r b t) (hg : RectangleIntegrable g l r b t) :
    rectangleBoundary (fun z => f z+g z) l r b t=
      rectangleBoundary f l r b t+rectangleBoundary g l r b t := by
  unfold rectangleBoundary
  rw [intervalIntegral.integral_add hf.1 hg.1,intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1,intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  ring

theorem rectangle_boundary_const_mul (f : ℂ→ℂ) (l r b t : ℝ) (c : ℂ) :
    rectangleBoundary (fun z => c*f z) l r b t=c*rectangleBoundary f l r b t := by
  unfold rectangleBoundary
  simp_rw [intervalIntegral.integral_const_mul]
  ring

theorem rectangle_integrable_sum {ι : Type*} (s : Finset ι) (f : ι→ℂ→ℂ) {l r b t : ℝ}
    (hf : ∀ j∈s,RectangleIntegrable (f j) l r b t) :
    RectangleIntegrable (fun z => ∑ j∈s,f j z) l r b t := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [Finset.sum_fn] using IntervalIntegrable.sum s (fun j hj => (hf j hj).1)
  · simpa only [Finset.sum_fn] using IntervalIntegrable.sum s (fun j hj => (hf j hj).2.1)
  · simpa only [Finset.sum_fn] using IntervalIntegrable.sum s (fun j hj => (hf j hj).2.2.1)
  · simpa only [Finset.sum_fn] using IntervalIntegrable.sum s (fun j hj => (hf j hj).2.2.2)

theorem rectangle_boundary_sum {ι : Type*} (s : Finset ι) (f : ι→ℂ→ℂ) {l r b t : ℝ}
    (hf : ∀ j∈s,RectangleIntegrable (f j) l r b t) :
    rectangleBoundary (fun z => ∑ j∈s,f j z) l r b t=
      ∑ j∈s,rectangleBoundary (f j) l r b t := by
  unfold rectangleBoundary
  rw [intervalIntegral.integral_finset_sum (fun j hj => (hf j hj).1),
    intervalIntegral.integral_finset_sum (fun j hj => (hf j hj).2.1),
    intervalIntegral.integral_finset_sum (fun j hj => (hf j hj).2.2.1),
    intervalIntegral.integral_finset_sum (fun j hj => (hf j hj).2.2.2)]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum]

/-- A center value never enters a genuine surrounding rectangle edge. -/
theorem rectangle_congr_off_center (a : ℂ) {f g : ℂ→ℂ} {l r b t : ℝ}
    (hl : l<a.re) (hr : a.re<r) (hb : b<a.im) (ht : a.im<t)
    (he : ∀ z : ℂ,z≠a → f z=g z) :
    (RectangleIntegrable f l r b t ↔ RectangleIntegrable g l r b t) ∧
      rectangleBoundary f l r b t=rectangleBoundary g l r b t := by
  have hB (x : ℝ) : f (point 1 x b)=g (point 1 x b) :=
    he _ (sub_ne_zero.mp (horizontal_difference_ne_zero a hb.ne x))
  have hT (x : ℝ) : f (point 1 x t)=g (point 1 x t) :=
    he _ (sub_ne_zero.mp (horizontal_difference_ne_zero a ht.ne' x))
  have hR (y : ℝ) : f (point 1 r y)=g (point 1 r y) :=
    he _ (sub_ne_zero.mp (vertical_difference_ne_zero a hr.ne' y))
  have hL (y : ℝ) : f (point 1 l y)=g (point 1 l y) :=
    he _ (sub_ne_zero.mp (vertical_difference_ne_zero a hl.ne y))
  unfold RectangleIntegrable rectangleBoundary
  simp_rw [hB,hT,hR,hL]
  exact ⟨trivial,trivial⟩

theorem rectangle_analytic_integrable (f : ℂ→ℂ) {l r b t : ℝ} (hlr : l≤r) (hbt : b≤t)
    (hf : AnalyticOnNhd ℂ f (uIcc l r ×ℂ uIcc b t)) : RectangleIntegrable f l r b t := by
  have h := analytic_physical_edges (Or.inl rfl) f hlr hbt (by simpa only [cellRect,one_mul] using hf)
  exact ⟨h.1,h.2.1,h.2.2.2,h.2.2.1⟩

/-- Boundary linearity evaluates MAIN's already derived finite Laurent
sum; it is not a new Laurent expansion or pole-order hypothesis. -/
theorem rectangle_finite_laurent_sum (a : ℂ) (m : ℕ) (c : ℕ→ℂ) {l r b t : ℝ}
    (hl : l<a.re) (hr : a.re<r) (hb : b<a.im) (ht : a.im<t) :
    RectangleIntegrable (fun z => ∑ j∈range (m+1),c j/(z-a)^(m+1-j)) l r b t ∧
      rectangleBoundary (fun z => ∑ j∈range (m+1),c j/(z-a)^(m+1-j)) l r b t=
        (2*Real.pi:ℂ)*I*c m := by
  have hn (j : ℕ) (hj : j∈range (m+1)) : 0<m+1-j := by
    have := mem_range.mp hj
    omega
  have hi (j : ℕ) (hj : j∈range (m+1)) :
      RectangleIntegrable (fun z => c j*((z-a)⁻¹)^(m+1-j)) l r b t :=
    rectangle_integrable_const_mul (rectangle_positive_power a (m+1-j) (hn j hj) hl hr hb ht).1 (c j)
  simp only [div_eq_mul_inv,←inv_pow]
  refine ⟨rectangle_integrable_sum (range (m+1)) _ hi,?_⟩
  rw [rectangle_boundary_sum (range (m+1)) _ hi]
  have he (j : ℕ) (hj : j∈range (m+1)) :
      rectangleBoundary (fun z => c j*((z-a)⁻¹)^(m+1-j)) l r b t=
        if j=m then (2*Real.pi:ℂ)*I*c m else 0 := by
    rw [rectangle_boundary_const_mul,
      (rectangle_positive_power a (m+1-j) (hn j hj) hl hr hb ht).2]
    by_cases heq : j=m
    · subst j
      simp
      ring
    · have hj1 : m+1-j≠1 := by have := mem_range.mp hj;omega
      simp [heq,hj1]
  rw [sum_congr rfl he]
  simp

end RWZ.SpectralContourCompletion
