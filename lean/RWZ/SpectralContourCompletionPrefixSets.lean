import RWZ.SpectralContourCompletionPrefixIndices

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement PhysicalQNMZeros PhysicalQNM
open scoped Topology Interval BigOperators ComplexConjugate

/-- Actual finite-set partition. Classification and origin-clearance
proof arguments here are discharged by the physical construction in the
final facade; no finite-sum equality is assumed. -/
theorem actual_strict_tail_sets {ell : ℕ} {hell : 2≤ell} {c A C : ℝ}
    (P0 P : ContourPlan ell hell c) (hc : 0<c) (N m : ℕ)
    (hR0 : P0.R=goodRadius N) (hR : P.R=goodRadius m)
    (hwide0 : height+1≤P0.R) (hwide : height+1≤P.R) (hA : A≤P0.R)
    (he0 : P0.ε<1/8) (he : P.ε<1/8)
    (hclear : ∀ (σ : ℝ) (k : ℂ),(σ=1 ∨ σ= -1) → k∈originBox P0.ε →
      0<σ*k.re → ¬AllPossible ell hell k)
    (hhigh : ∀ (σ : ℝ) (k : ℂ),(σ=1 ∨ σ= -1) → 0<σ*k.re → A≤‖k‖ →
      AllPossible ell hell k → ∃ n : ℕ,
        (σ=1 ∧ k=kPole ell hell n) ∨ (σ= -1 ∧ k=I*conj (sPole ell hell n)))
    (hroots : ∀n : ℕ,N≤n → PhysicalRootFacts ell hell n C) :
    (strictOrdinaryPoints P 1\strictOrdinaryPoints P0 1)=
      (Finset.Ico N m).image (kPole ell hell) ∧
    (strictOrdinaryPoints P (-1)\strictOrdinaryPoints P0 (-1))=
      (Finset.Ico N m).image (fun n=>I*conj (sPole ell hell n)) := by
  classical
  constructor
  · ext k
    constructor
    · intro hk
      obtain ⟨hP,hnP0⟩ := Finset.mem_sdiff.mp hk
      have hs := (Finset.mem_filter.mp hP).2
      have hn : k∉P0.F := fun hh=>hnP0 (Finset.mem_filter.mpr ⟨hh,hs⟩)
      obtain ⟨n,hN,hm,heq⟩ := actual_new_point_selected_index P0 P hc N m hR0 hR
        hwide0 hwide hA (fun k hk hs=>hclear 1 k (Or.inl rfl) hk hs) hhigh (Or.inl rfl) hP hn
      rcases heq with heq|heq
      · exact Finset.mem_image.mpr ⟨n,Finset.mem_Ico.mpr ⟨hN,hm⟩,heq.2.symm⟩
      · norm_num at heq
    · intro hk
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hk
      have hn' := Finset.mem_Ico.mp hn
      have hphys := hroots n hn'.1
      have hP := (actual_selected_pair_plan_membership P hc m n hphys hR hwide he).1.mpr hn'.2
      have hP0 := (actual_selected_pair_plan_membership P0 hc N n hphys hR0 hwide0 he0).1
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hP,?_⟩,?_⟩
      · simpa only [one_mul] using (selected_frequency_coordinates ell hell n).1
      · intro hk
        have hh := hP0.mp (Finset.mem_filter.mp hk).1
        omega
  · ext k
    constructor
    · intro hk
      obtain ⟨hP,hnP0⟩ := Finset.mem_sdiff.mp hk
      have hs := (Finset.mem_filter.mp hP).2
      have hn : k∉P0.F := fun hh=>hnP0 (Finset.mem_filter.mpr ⟨hh,hs⟩)
      obtain ⟨n,hN,hm,heq⟩ := actual_new_point_selected_index P0 P hc N m hR0 hR
        hwide0 hwide hA (fun k hk hs=>hclear (-1) k (Or.inr rfl) hk hs) hhigh (Or.inr rfl) hP hn
      rcases heq with heq|heq
      · norm_num at heq
      · exact Finset.mem_image.mpr ⟨n,Finset.mem_Ico.mpr ⟨hN,hm⟩,heq.2.symm⟩
    · intro hk
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hk
      have hn' := Finset.mem_Ico.mp hn
      have hphys := hroots n hn'.1
      have hP := (actual_selected_pair_plan_membership P hc m n hphys hR hwide he).2.mpr hn'.2
      have hP0 := (actual_selected_pair_plan_membership P0 hc N n hphys hR0 hwide0 he0).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hP,?_⟩,?_⟩
      · rw [(selected_conjugate_frequency ell hell n).1]
        linarith [(selected_frequency_coordinates ell hell n).1]
      · intro hk
        have hh := hP0.mp (Finset.mem_filter.mp hk).1
        omega

end RWZ.SpectralContourCompletion
