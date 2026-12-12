import RWZ.SpectralContourCompletionPrefixSets

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement PhysicalQNMZeros PhysicalQNM
open scoped Topology Interval BigOperators ComplexConjugate

/-- Exact finite identity, with low multiple/source-zero coefficients
unchanged and the actual BOTH-bank high terms paired. All classification
and small-source-W proof arguments are physical inputs to the later
automatic facade, never an assumed finite-sum or asymptotic identity. -/
theorem actual_finite_prefix_pair_sum {ell : ℕ} {hell : 2≤ell} {c A C : ℝ}
    (P0 P : ContourPlan ell hell c) (hc : 0<c) (N m : ℕ) (hNm : N≤m)
    (hR0 : P0.R=goodRadius N) (hR : P.R=goodRadius m)
    (hwide0 : height+1≤P0.R) (hwide : height+1≤P.R) (hA : A≤P0.R)
    (he0 : P0.ε<1/8) (he : P.ε<1/8) (hemono : P.ε≤P0.ε)
    (hclear : ∀ (σ : ℝ) (k : ℂ),(σ=1 ∨ σ= -1) → k∈originBox P0.ε →
      0<σ*k.re → ¬AllPossible ell hell k)
    (hhigh : ∀ (σ : ℝ) (k : ℂ),(σ=1 ∨ σ= -1) → 0<σ*k.re → A≤‖k‖ →
      AllPossible ell hell k → ∃ n : ℕ,
        (σ=1 ∧ k=kPole ell hell n) ∨ (σ= -1 ∧ k=I*conj (sPole ell hell n)))
    (hroots : ∀n : ℕ,N≤n → PhysicalRootFacts ell hell n C)
    (p : Parity) (T X Y : ℝ) :
    actualOrdinarySpectralSum P p T X Y=actualOrdinarySpectralSum P0 p T X Y+
      ∑n∈Finset.Ico N m,actualQNMPairedTerm p ell hell n X Y T := by
  classical
  have hrmono : P0.R≤P.R := by
    rw [hR0,hR]
    have hn : (N:ℝ)≤(m:ℝ) := by exact_mod_cast hNm
    unfold goodRadius
    linarith
  have hsubp := actual_strict_points_mono (σ:=1) P0 P hrmono hemono
  have hsubm := actual_strict_points_mono (σ:= -1) P0 P hrmono hemono
  have hsets := actual_strict_tail_sets P0 P hc N m hR0 hR hwide0 hwide hA he0 he hclear hhigh hroots
  let fp := ordinaryCoefficient P p 1 (Or.inl rfl) T X Y
  let fm := ordinaryCoefficient P p (-1) (Or.inr rfl) T X Y
  have hpos := Finset.sum_sdiff (f:=fp) hsubp
  have hneg := Finset.sum_sdiff (f:=fm) hsubm
  have hbas (σ : ℝ) (hσ : σ=1 ∨ σ= -1) :
      (∑k∈strictOrdinaryPoints P0 σ,ordinaryCoefficient P p σ hσ T X Y k)=
      ∑k∈strictOrdinaryPoints P0 σ,ordinaryCoefficient P0 p σ hσ T X Y k := by
    apply Finset.sum_congr rfl
    intro k hk
    have h0 := Finset.mem_filter.mp hk
    exact actual_ordinary_coefficient_plan_independent P P0 p hσ T X Y
      (Finset.mem_filter.mp (actual_strict_points_mono P0 P hrmono hemono hk)).1 h0.1 h0.2
  have himp : (∑k∈(Finset.Ico N m).image (kPole ell hell),fp k)=
      ∑n∈Finset.Ico N m,fp (kPole ell hell n) :=
    Finset.sum_image (fun _ _ _ _ heq=>selected_kPole_injective ell hell heq)
  have himm : (∑k∈(Finset.Ico N m).image (fun n=>I*conj (sPole ell hell n)),fm k)=
      ∑n∈Finset.Ico N m,fm (I*conj (sPole ell hell n)) :=
    Finset.sum_image (fun _ _ _ _ heq=>selected_conjugate_k_injective ell hell heq)
  rw [hsets.1,himp] at hpos
  rw [hsets.2,himm] at hneg
  change (∑n∈Finset.Ico N m,fp (kPole ell hell n))+
    (∑k∈strictOrdinaryPoints P0 1,ordinaryCoefficient P p 1 (Or.inl rfl) T X Y k)=_ at hpos
  change (∑n∈Finset.Ico N m,fm (I*conj (sPole ell hell n)))+
    (∑k∈strictOrdinaryPoints P0 (-1),ordinaryCoefficient P p (-1) (Or.inr rfl) T X Y k)=_ at hneg
  rw [hbas 1 (Or.inl rfl)] at hpos
  rw [hbas (-1) (Or.inr rfl)] at hneg
  have hpair : (-I)*((∑n∈Finset.Ico N m,fp (kPole ell hell n))+
      (∑n∈Finset.Ico N m,fm (I*conj (sPole ell hell n))))=
      ∑n∈Finset.Ico N m,actualQNMPairedTerm p ell hell n X Y T := by
    rw [←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hi := Finset.mem_Ico.mp hn
    have hp := actual_selected_pair_plan_membership P hc m n (hroots n hi.1) hR hwide he
    exact actual_QNM_pair_coefficient P p n (hroots n hi.1) T X Y (hp.1.mpr hi.2) (hp.2.mpr hi.2)
  have hdict (Q : ContourPlan ell hell c) : ordinaryResidueSum Q p T X Y=
      (∑k∈strictOrdinaryPoints Q 1,ordinaryCoefficient Q p 1 (Or.inl rfl) T X Y k)+
      ∑k∈strictOrdinaryPoints Q (-1),ordinaryCoefficient Q p (-1) (Or.inr rfl) T X Y k := by
    simp only [ordinaryResidueSum,strictOrdinaryPoints,one_mul,neg_one_mul,neg_pos]
  unfold actualOrdinarySpectralSum
  rw [hdict P,hdict P0]
  dsimp only [fp,fm] at hpos hneg hpair
  linear_combination I*hpos+I*hneg+hpair

end RWZ.SpectralContourCompletion
