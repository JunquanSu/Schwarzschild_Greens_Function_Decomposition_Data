import RWZ.SpectralContourCompletionQNMInjective

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement PhysicalQNMZeros PhysicalQNM
open scoped Topology Interval BigOperators ComplexConjugate

noncomputable def strictOrdinaryPoints {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (σ : ℝ) : Finset ℂ := by
  classical
  exact P.F.filter (fun k=>0<σ*k.re)

theorem actual_strict_points_mono {ell : ℕ} {hell : 2≤ell} {c σ : ℝ}
    (P0 P : ContourPlan ell hell c) (hR : P0.R≤P.R) (he : P.ε≤P0.ε) :
    strictOrdinaryPoints P0 σ⊆strictOrdinaryPoints P σ := by
  classical
  intro k hk
  obtain ⟨hf,hs⟩ := Finset.mem_filter.mp hk
  have h0 := (P0.exact_set k).mp hf
  apply Finset.mem_filter.mpr
  refine ⟨(P.exact_set k).mpr ⟨?_,?_,h0.2.2⟩,hs⟩
  · exact ⟨⟨by linarith [h0.1.1.1],h0.1.1.2.trans hR⟩,
      ⟨by linarith [h0.1.2.1],h0.1.2.2⟩⟩
  · intro ho
    exact h0.2.1 ⟨ho.1.trans_le he,ho.2.trans_le he⟩

/-- Finite geometric bookkeeping. The small-origin exclusion in this
INTERMEDIATE lemma is supplied later by the actual common source-W
window; it is not a desired finite-sum or root-matching premise. -/
theorem actual_new_strict_point_large {ell : ℕ} {hell : 2≤ell} {c σ : ℝ}
    (P0 P : ContourPlan ell hell c) (hc : 0<c)
    (hclear : ∀ k : ℂ,k∈originBox P0.ε → 0<σ*k.re → ¬AllPossible ell hell k)
    {k : ℂ} (hk : k∈strictOrdinaryPoints P σ) (hn : k∉P0.F) : P0.R≤‖k‖ := by
  obtain ⟨hF,hs⟩ := Finset.mem_filter.mp hk
  have hp := (P.exact_set k).mp hF
  have hi : k∉originBox P0.ε := fun ho=>hclear k ho hs hp.2.2
  have hb : k∉outerBox P0.R c := fun ho=>hn ((P0.exact_set k).mpr ⟨ho,hi,hp.2.2⟩)
  by_contra hlarge
  have hnorm : ‖k‖<P0.R := lt_of_not_ge hlarge
  have hr := (Complex.abs_re_le_norm k).trans_lt hnorm
  have him := (Complex.abs_im_le_norm k).trans_lt hnorm
  have hk0 : k≠0 := by intro he;subst k;simp at hs
  have hi0 : k.im≤0 := by
    by_contra hu
    exact all_possible_not_upper ell hell (lt_of_not_ge hu) hp.2.2
  exact hb ⟨⟨(abs_lt.mp hr).1.le,(abs_lt.mp hr).2.le⟩,
    ⟨(abs_lt.mp him).1.le,hi0.trans hc.le⟩⟩

end RWZ.SpectralContourCompletion
