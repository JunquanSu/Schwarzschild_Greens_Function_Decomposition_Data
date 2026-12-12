import RWZ.SpectralContourRefinementCutAtoms

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

/-- Restored regular NIA atoms, with their SIGNED fine-minus-coarse
coefficients. This is not an inclusion of retained cuts. -/
noncomputable def literalSignedRestoredCut {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) (p : Parity) (T X Y : ℝ) : ℂ :=
  ∑ i∈range 5,∑ j∈range (n+1),
    (fineAxisWeight P n j-axisWeight ell hell P i)*actualCommonCutAtom P n p T X Y i j

theorem actual_literal_restoration_dictionary {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) (p : Parity) (T X Y : ℝ) :
    actualSignedRestoredCut P n p T X Y=literalSignedRestoredCut P n p T X Y := by
  unfold actualSignedRestoredCut literalSignedRestoredCut
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  by_cases hn : fineAxisWeight P n j-axisWeight ell hell P i=0
  · rw [hn,zero_mul,zero_mul]
  · rw [actual_common_atom_cut_dictionary P n p T X Y (mem_range.mp hi) (mem_range.mp hj) hn]

theorem actual_termwise_NIA_restoration {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) (p : Parity) (T X Y : ℝ) :
    fineRemainingCut P n p T X Y=remainingCut ell hell P p T X Y+
      literalSignedRestoredCut P n p T X Y := by
  have h := actual_signed_cut_restoration P n p T X Y
  rw [actual_literal_restoration_dictionary P n p T X Y] at h
  linear_combination h

/-- Production finite connected path identity, retaining literal actual
NIA atoms, the origin shell and EACH named finite possible-pole cycle. -/
theorem actual_literal_named_finite_identity {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    (hc : 0<c) {P : ContourPlan ell hell c} (Q : Refinement P η)
    (p : Parity) (T X Y : ℝ) :
    (2*Real.pi:ℂ)*finiteBromwich p ell hell c hc P.R T X Y+
      outerBoundary ell hell P p T X Y+namedOriginCycle P Q.n p T X Y+
      (∑ k∈P.F,namedPoleCycle P Q.n k p T X Y)+
      I*(remainingCut ell hell P p T X Y+literalSignedRestoredCut P Q.n p T X Y)=0 := by
  have h := actual_named_restored_finite_identity hc Q p T X Y
  rwa [actual_literal_restoration_dictionary P Q.n p T X Y] at h

theorem actual_literal_coarse_named_restoration {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    (hc : 0<c) {P : ContourPlan ell hell c} (Q : Refinement P η)
    (p : Parity) (T X Y : ℝ) :
    excludedLoops ell hell P p T X Y-namedOriginCycle P Q.n p T X Y-
      (∑ k∈P.F,namedPoleCycle P Q.n k p T X Y)=I*literalSignedRestoredCut P Q.n p T X Y := by
  have h := actual_coarse_named_restoration hc Q p T X Y
  rwa [actual_literal_restoration_dictionary P Q.n p T X Y] at h

end RWZ.SpectralContourRefinement
