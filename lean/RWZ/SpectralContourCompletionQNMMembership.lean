import RWZ.SpectralContourCompletionQNMExhaustion

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement PhysicalQNMZeros PhysicalQNM ExteriorJost
open scoped Topology Interval BigOperators ComplexConjugate

theorem actual_selected_pair_possible (ell : ℕ) (hell : 2≤ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) :
    AllPossible ell hell (kPole ell hell n) ∧ AllPossible ell hell (I*conj (sPole ell hell n)) := by
  have hb := selected_frequency_coordinates ell hell n
  have hm := selected_conjugate_frequency ell hell n
  have hminus : ContinuedUP.fullW .axial ell hell (-1) (conj (sPole ell hell n))=0 :=
    (PhysicalIncidence.Ainc_zero_iff_fullW_zero .axial ell hell (-1)
      (by simpa using hf.frequency_nonzero)).mp (PhysicalQNMPaired.actual_opposite_simple_zero ell hell n hf).1
  constructor
  · apply possible_mem_all .axial ell hell (Or.inl rfl) (by simpa using hb.1.le)
    refine Or.inr ⟨hb.2.2.1.le,Or.inl ⟨hb.1.ne',?_⟩⟩
    simpa only [kPole,←mul_assoc,neg_mul,I_mul_I,neg_neg,one_mul] using hf.wronskian_zero
  · have hleft : 0<(-1:ℝ)*(I*conj (sPole ell hell n)).re := by rw [hm.1];linarith [hb.1]
    apply possible_mem_all .axial ell hell (Or.inr rfl) hleft.le
    refine Or.inr ⟨by rw [hm.2];exact hb.2.2.1.le,Or.inl ⟨?_,?_⟩⟩
    · rw [hm.1]
      exact neg_ne_zero.mpr hb.1.ne'
    · simpa only [←mul_assoc,neg_mul,I_mul_I,neg_neg,one_mul] using hminus

theorem actual_selected_pair_plan_membership {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (hc : 0<c) (m n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) (hR : P.R=goodRadius m)
    (hwide : height+1≤P.R) (heps : P.ε<1/8) :
    (kPole ell hell n∈P.F ↔ n<m) ∧
      (I*conj (sPole ell hell n)∈P.F ↔ n<m) := by
  have hpos := actual_selected_pair_possible ell hell n hf
  have haway := selected_outside_small_origin ell hell n heps
  constructor
  · rw [P.exact_set]
    simp only [hpos.1,haway.1,not_false_eq_true,and_true]
    rw [hR]
    exact selected_good_box_iff ell hell m n hc (hR ▸ hwide)
  · rw [P.exact_set]
    simp only [hpos.2,haway.2,not_false_eq_true,and_true]
    rw [hR]
    exact selected_conjugate_good_box_iff ell hell m n hc (hR ▸ hwide)

/-- The physically automatic finite paired term, including exact R_m
enumeration. The only data supplied by the caller are an actual finite
plan, its explicit radius and harmless small/large geometric thresholds. -/
theorem actual_selected_pair_finite_term (ell : ℕ) (hell : 2≤ell) :
    ∃ N : ℕ,∀ n : ℕ,N≤n → ∀ (p : Parity) (T X Y c : ℝ)
      (P : ContourPlan ell hell c),0<c → ∀m : ℕ,P.R=goodRadius m →
      height+1≤P.R → P.ε<1/8 → n<m →
      (-I)*(ordinaryCoefficient P p 1 (Or.inl rfl) T X Y (kPole ell hell n)+
        ordinaryCoefficient P p (-1) (Or.inr rfl) T X Y (I*conj (sPole ell hell n)))=
        actualQNMPairedTerm p ell hell n X Y T := by
  obtain ⟨N,C,_hC,hr⟩ := actual_physical_qnm_zeros ell hell
  refine ⟨N,?_⟩
  intro n hn p T X Y c P hc m hR hwide heps hnm
  have hm := actual_selected_pair_plan_membership P hc m n (hr n hn) hR hwide heps
  exact actual_QNM_pair_coefficient P p n (hr n hn) T X Y (hm.1.mpr hnm) (hm.2.mpr hnm)

end RWZ.SpectralContourCompletion
