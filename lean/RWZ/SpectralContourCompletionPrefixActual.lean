import RWZ.SpectralContourCompletionPrefixWindow

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement PhysicalQNMZeros PhysicalQNM
open scoped Topology Interval BigOperators ComplexConjugate

/-- Physical-only finite-prefix construction. The automatic source-W
window, high-zero exhaustion, selected roots and finite-plan geometry
discharge EVERY earlier proof parameter. Low poles need not be simple;
the prefix is the actual derivative/factorial finite sum on P0. -/
theorem actual_finite_prefix_data (ell : ℕ) (hell : 2≤ell) (c : ℝ) (hc : 0<c) :
    ∃ (N : ℕ) (P0 : ContourPlan ell hell c) (C : ℝ),0<C ∧
      (∀n : ℕ,N≤n → PhysicalRootFacts ell hell n C) ∧ P0.R=goodRadius N ∧ P0.ε<1/8 ∧
      ∀ (m : ℕ),N≤m → ∀P : ContourPlan ell hell c,P.R=goodRadius m → P.ε≤P0.ε →
        ∀ (p : Parity) (T X Y : ℝ),
          actualOrdinarySpectralSum P p T X Y=actualOrdinarySpectralSum P0 p T X Y+
            ∑n∈Finset.Ico N m,actualQNMPairedTerm p ell hell n X Y T := by
  obtain ⟨A,Nx,_hA,hhigh⟩ := actual_high_strict_possible_exhaustion ell hell
  obtain ⟨Nr,C,hC,hroots⟩ := actual_physical_qnm_zeros ell hell
  obtain ⟨Ap,_hAp,hplan⟩ := actual_plan_at_good_radius ell hell c hc
  obtain ⟨ε₀,hε₀,hεq,hclear⟩ := actual_small_origin_has_no_strict_possible ell hell
  have hlarge : ∀ᶠn : ℕ in atTop,Nr≤n ∧ max Ap (max A (height+1))≤goodRadius n :=
    (eventually_ge_atTop Nr).and (good_radius_atTop.eventually_ge_atTop (max Ap (max A (height+1))))
  obtain ⟨N,hN,hlargeN⟩ := hlarge.exists
  have hApN : Ap≤goodRadius N := (le_max_left _ _).trans hlargeN
  have hAN : A≤goodRadius N := ((le_max_left A (height+1)).trans (le_max_right Ap _)).trans hlargeN
  have hwideN : height+1≤goodRadius N := ((le_max_right A (height+1)).trans (le_max_right Ap _)).trans hlargeN
  obtain ⟨P0,hR0,he0,_hgood⟩ := hplan N hApN ε₀ hε₀
  refine ⟨N,P0,C,hC,(fun n hn=>hroots n (hN.trans hn)),hR0,he0.trans hεq,?_⟩
  intro m hNm P hR he p T X Y
  have hRm : goodRadius N≤goodRadius m := by
    have hn : (N:ℝ)≤(m:ℝ) := by exact_mod_cast hNm
    unfold goodRadius
    linarith
  apply actual_finite_prefix_pair_sum P0 P hc N m hNm hR0 hR
    (hR0.symm ▸ hwideN) (hR.symm ▸ hwideN.trans hRm) (hR0.symm ▸ hAN)
    (he0.trans hεq) (he.trans_lt (he0.trans hεq)) he
  · exact fun σ k hσ hk hs=>hclear P0.ε he0.le σ k hσ hk hs
  · intro σ k hσ hs hn hk
    obtain ⟨n,_hn,heq⟩ := hhigh σ k hσ hs hn hk
    exact ⟨n,heq⟩
  · exact fun n hn=>hroots n (hN.trans hn)

end RWZ.SpectralContourCompletion
