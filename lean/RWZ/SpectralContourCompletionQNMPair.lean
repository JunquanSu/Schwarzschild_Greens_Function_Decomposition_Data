import RWZ.SpectralContourCompletionQNMLimits

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement PhysicalQNMZeros
open scoped Topology Interval BigOperators ComplexConjugate

/-- The existing physical paired term, without introducing a model pair. -/
noncomputable def actualQNMPairedTerm (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (n : ℕ) (X Y T : ℝ) : ℂ :=
  Parity.rec (PhysicalQNMPaired.pairedMode ell hell n X Y T)
    (PolarQNMPaired.pairedMode ell hell n X Y T) p

theorem actual_pair_source_dictionary (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (n : ℕ) (X Y T : ℝ) :
    actualQNMPairedTerm p ell hell n X Y T=
      Complex.exp (sPole ell hell n*(T:ℂ))*actualQNMSourceS p ell hell n X Y+
      Complex.exp (conj (sPole ell hell n)*(T:ℂ))*conj (actualQNMSourceS p ell hell n X Y) := by
  cases p with
  | axial => simpa only [actualQNMPairedTerm,actualQNMSourceS] using
      PhysicalQNMPaired.actual_time_pair ell hell n X Y T
  | polar => simpa only [actualQNMPairedTerm,actualQNMSourceS] using
      PolarQNMPaired.actual_time_pair ell hell n X Y T

/-- BOTH actual finite-bank coefficients are paired before applying the
clockwise inverse factor. There is no additional sign on the left bank. -/
theorem actual_QNM_pair_coefficient {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (p : Parity) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) (T X Y : ℝ)
    (hp : kPole ell hell n∈P.F) (hm : I*conj (sPole ell hell n)∈P.F) :
    (-I)*(ordinaryCoefficient P p 1 (Or.inl rfl) T X Y (kPole ell hell n)+
      ordinaryCoefficient P p (-1) (Or.inr rfl) T X Y (I*conj (sPole ell hell n)))=
      actualQNMPairedTerm p ell hell n X Y T := by
  have hleft : 0<(-1:ℝ)*(I*conj (sPole ell hell n)).re := by
    simpa only [mul_re,I_re,I_im,conj_re,conj_im,zero_mul,one_mul,zero_sub,
      neg_mul,one_mul,neg_neg] using neg_pos.mpr hf.plus_bank
  have hl := actual_both_QNM_k_limits p ell hell n hf X Y
  rw [actual_coefficient_of_k_limit P p (Or.inl rfl) T X Y hp
      (by simpa only [one_mul] using hf.physical_frequency_right) hl.1,
    actual_coefficient_of_k_limit P p (Or.inr rfl) T X Y hm hleft hl.2,
    actual_pair_source_dictionary]
  rw [mul_add]
  simpa only [kPole,mul_assoc] using congrArg₂ (fun a b : ℂ => a+b)
    (PhysicalQNMPaired.clockwise_s_weight (sPole ell hell n) (actualQNMSourceS p ell hell n X Y) T)
    (PhysicalQNMPaired.clockwise_s_weight (conj (sPole ell hell n)) (conj (actualQNMSourceS p ell hell n X Y)) T)

/-- High-root existence, simplicity, both source normalizations and bank
orientation are conclusions of the frozen physical chain. Plan membership
only says that these two terms occur in the finite sum being evaluated. -/
theorem actual_high_QNM_pair_coefficients (ell : ℕ) (hell : 2≤ell) :
    ∃ N : ℕ,∀ n : ℕ,N≤n → ∀ (p : Parity) (T X Y c : ℝ)
      (P : ContourPlan ell hell c),kPole ell hell n∈P.F →
      I*conj (sPole ell hell n)∈P.F →
      (-I)*(ordinaryCoefficient P p 1 (Or.inl rfl) T X Y (kPole ell hell n)+
        ordinaryCoefficient P p (-1) (Or.inr rfl) T X Y (I*conj (sPole ell hell n)))=
        actualQNMPairedTerm p ell hell n X Y T := by
  obtain ⟨N,C,_hC,hr⟩ := actual_physical_qnm_zeros ell hell
  exact ⟨N,fun n hn p T X Y _c P hp hm => actual_QNM_pair_coefficient P p n (hr n hn) T X Y hp hm⟩

end RWZ.SpectralContourCompletion
