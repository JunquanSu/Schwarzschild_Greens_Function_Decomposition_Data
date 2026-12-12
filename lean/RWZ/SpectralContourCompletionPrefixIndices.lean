import RWZ.SpectralContourCompletionPrefixGeometry

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement PhysicalQNMZeros PhysicalQNM
open scoped Topology Interval BigOperators ComplexConjugate

/-- Intermediate finite geometry using the already proved exhaustive
high-zero classification. The physical facade supplies hhigh from the
frozen actual source-W theorem and hclear from its actual origin window. -/
theorem actual_new_point_selected_index {ell : ℕ} {hell : 2≤ell} {c σ A : ℝ}
    (P0 P : ContourPlan ell hell c) (hc : 0<c) (N m : ℕ)
    (hR0 : P0.R=goodRadius N) (hR : P.R=goodRadius m)
    (hwide0 : height+1≤P0.R) (hwide : height+1≤P.R) (hA : A≤P0.R)
    (hclear : ∀ k : ℂ,k∈originBox P0.ε → 0<σ*k.re → ¬AllPossible ell hell k)
    (hhigh : ∀ (σ : ℝ) (k : ℂ),(σ=1 ∨ σ= -1) → 0<σ*k.re → A≤‖k‖ →
      AllPossible ell hell k → ∃ n : ℕ,
        (σ=1 ∧ k=kPole ell hell n) ∨ (σ= -1 ∧ k=I*conj (sPole ell hell n)))
    (hσ : σ=1 ∨ σ= -1) {k : ℂ}
    (hk : k∈strictOrdinaryPoints P σ) (hn : k∉P0.F) :
    ∃ n : ℕ,N≤n ∧ n<m ∧
      ((σ=1 ∧ k=kPole ell hell n) ∨ (σ= -1 ∧ k=I*conj (sPole ell hell n))) := by
  have hp := (P.exact_set k).mp (Finset.mem_filter.mp hk).1
  have hs := (Finset.mem_filter.mp hk).2
  have hlarge := actual_new_strict_point_large P0 P hc hclear hk hn
  have haway : k∉originBox P0.ε := fun ho=>hclear k ho hs hp.2.2
  obtain ⟨n,he⟩ := hhigh σ k hσ hs (hA.trans hlarge) hp.2.2
  have hnm : n<m := by
    rcases he with he|he
    · apply (selected_good_box_iff ell hell m n hc (hR ▸ hwide)).mp
      simpa only [←hR,←he.2] using hp.1
    · apply (selected_conjugate_good_box_iff ell hell m n hc (hR ▸ hwide)).mp
      simpa only [←hR,←he.2] using hp.1
  have hNn : N≤n := by
    by_contra hbad
    have hnN : n<N := lt_of_not_ge hbad
    have ho : k∈outerBox P0.R c := by
      rcases he with he|he
      · have hb := (selected_good_box_iff ell hell N n hc (hR0 ▸ hwide0)).mpr hnN
        simpa only [←hR0,←he.2] using hb
      · have hb := (selected_conjugate_good_box_iff ell hell N n hc (hR0 ▸ hwide0)).mpr hnN
        simpa only [←hR0,←he.2] using hb
    exact hn ((P0.exact_set k).mpr ⟨ho,haway,hp.2.2⟩)
  exact ⟨n,hNn,hnm,he⟩

end RWZ.SpectralContourCompletion
