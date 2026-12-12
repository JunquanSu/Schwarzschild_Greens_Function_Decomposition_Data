import RWZ.SpectralContourRefinementResidue

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open SpectralContourCompletion SpectralContourRemoval
open scoped Topology BigOperators

noncomputable def ordinaryResidueSum {ell : ℕ} {hell : 2 ≤ ell} {c : ℝ}
    (P : ContourPlan ell hell c) (p : Parity) (T X Y : ℝ) : ℂ :=
  (∑ a∈P.F.filter (fun a => 0 < a.re),ordinaryCoefficient P p 1 (Or.inl rfl) T X Y a)+
    ∑ a∈P.F.filter (fun a => a.re < 0),ordinaryCoefficient P p (-1) (Or.inr rfl) T X Y a

noncomputable def retainedAxisPoints {ell : ℕ} {hell : 2 ≤ ell} {c : ℝ}
    (P : ContourPlan ell hell c) : Finset ℂ := by
  classical
  exact P.F.filter (fun a => a.re=0)

noncomputable def retainedAxisCycles {ell : ℕ} {hell : 2 ≤ ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) (p : Parity) (T X Y : ℝ) : ℂ :=
  ∑ a∈retainedAxisPoints P,namedPoleCycle P n a p T X Y

/-- Conservative possible centers are partitioned without dropping any
axis label. Zero coefficients are permitted at removable/source-zero points. -/
theorem actual_named_pole_sum_residues {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η) (p : Parity) (T X Y : ℝ) :
    (∑ a∈P.F,namedPoleCycle P Q.n a p T X Y)=
      (2*Real.pi:ℂ)*I*ordinaryResidueSum P p T X Y+retainedAxisCycles P Q.n p T X Y := by
  classical
  have he (a : ℂ) (ha : a∈P.F) : namedPoleCycle P Q.n a p T X Y=
      (if 0 < a.re then (2*Real.pi:ℂ)*I*ordinaryCoefficient P p 1 (Or.inl rfl) T X Y a else 0)+
      (if a.re < 0 then (2*Real.pi:ℂ)*I*ordinaryCoefficient P p (-1) (Or.inr rfl) T X Y a else 0)+
      (if a.re=0 then namedPoleCycle P Q.n a p T X Y else 0) := by
    by_cases hp : 0 < a.re
    · have hn : ¬a.re < 0 := by linarith
      have hz : a.re≠0 := ne_of_gt hp
      rw [if_pos hp,if_neg hn,if_neg hz,add_zero,add_zero]
      exact actual_named_strict_pole_residue Q p (Or.inl rfl) T X Y ha (by simpa using hp)
    · by_cases hn : a.re < 0
      · have hz : a.re≠0 := ne_of_lt hn
        rw [if_neg hp,if_pos hn,if_neg hz,zero_add,add_zero]
        exact actual_named_strict_pole_residue Q p (Or.inr rfl) T X Y ha (by simpa using neg_pos.mpr hn)
      · have hz : a.re=0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
        simp only [if_neg hp,if_neg hn,if_pos hz,zero_add]
  have hs := Finset.sum_congr rfl he
  simpa only [ordinaryResidueSum,retainedAxisCycles,retainedAxisPoints,Finset.sum_filter,
    Finset.sum_add_distrib,mul_add,Finset.mul_sum,mul_ite,mul_zero] using hs

/-- The genuine AS point remains in the AXIAL cycle sum; this ordinary
strict-bank evaluation does not delete or evaluate that contribution. -/
theorem actual_AS_in_retained_axis {ell : ℕ} {hell : 2 ≤ ell} {c : ℝ}
    (P : ContourPlan ell hell c) :
    -I*(darbouxGamma (multipoleL ell):ℂ)∈retainedAxisPoints P := by
  classical
  exact Finset.mem_filter.mpr ⟨actual_AS_in_finite_set ell hell P,by simp⟩

/-- ONE actual connected finite contour with ALL ordinary strict-bank
cycles evaluated. Axis/AS, origin and signed literal restoration remain. -/
theorem actual_ordinary_residue_finite_identity {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    (hc : 0 < c) {P : ContourPlan ell hell c} (Q : Refinement P η)
    (p : Parity) (T X Y : ℝ) :
    (2*Real.pi:ℂ)*finiteBromwich p ell hell c hc P.R T X Y+
      outerBoundary ell hell P p T X Y+namedOriginCycle P Q.n p T X Y+
      (2*Real.pi:ℂ)*I*ordinaryResidueSum P p T X Y+retainedAxisCycles P Q.n p T X Y+
      I*(remainingCut ell hell P p T X Y+literalSignedRestoredCut P Q.n p T X Y)=0 := by
  have h := actual_literal_named_finite_identity hc Q p T X Y
  rw [actual_named_pole_sum_residues Q p T X Y] at h
  linear_combination h

/-- Final physical-only producer facade. The geometry and every analytic
hypothesis used to evaluate each strict-bank rectangle are DERIVED. -/
theorem actual_finite_ordinary_residue_assembly (ell : ℕ) (hell : 2 ≤ ell)
    (c : ℝ) (hc : 0 < c) (M η : ℝ) (hη : 0 < η) :
    ∃ (P : ContourPlan ell hell c) (Q : Refinement P η),M < P.R ∧ P.ε < η ∧
      ∀ (p : Parity) (T X Y : ℝ),
        (2*Real.pi:ℂ)*finiteBromwich p ell hell c hc P.R T X Y+
          outerBoundary ell hell P p T X Y+namedOriginCycle P Q.n p T X Y+
          (2*Real.pi:ℂ)*I*ordinaryResidueSum P p T X Y+retainedAxisCycles P Q.n p T X Y+
          I*(remainingCut ell hell P p T X Y+literalSignedRestoredCut P Q.n p T X Y)=0 := by
  obtain ⟨P,Q,hR,hε⟩ := actual_refinement_exists ell hell c hc M η hη
  exact ⟨P,Q,hR,hε,fun p T X Y => actual_ordinary_residue_finite_identity hc Q p T X Y⟩

end RWZ.SpectralContourRefinement
