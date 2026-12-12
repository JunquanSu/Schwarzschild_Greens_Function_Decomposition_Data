import RWZ.SpectralContourCompletionFullData

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement
open scoped Topology Interval BigOperators

noncomputable def actualOrdinarySpectralSum {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (p : Parity) (T X Y : ℝ) : ℂ :=
  -I*ordinaryResidueSum P p T X Y

/-- Exact finite scalar rearrangement, retaining the full origin and
outer terms and the genuine AS coefficient. This is only algebra, not
an additional spectral or limiting hypothesis. -/
theorem actual_finite_residue_solve {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    (hc : 0<c) {P : ContourPlan ell hell c} {Q : Refinement P η}
    (G : OriginGridBlock Q) (p : Parity) (T X Y : ℝ)
    (h : (2*Real.pi:ℂ)*finiteBromwich p ell hell c hc P.R T X Y+
      outerBoundary ell hell P p T X Y+namedOriginCycle P Q.n p T X Y+
      (2*Real.pi:ℂ)*I*ordinaryResidueSum P p T X Y+
      (2*Real.pi:ℂ)*I*actualASWeightedCoefficient p ell T X Y-
      (2*Real.pi:ℂ)*(∫v in -yFine P Q.n G.bottom..P.R,NIAHighFrequency.rawTimeDensity p ell hell v X Y T)=0) :
    actualOrdinarySpectralSum P p T X Y=finiteBromwich p ell hell c hc P.R T X Y-
      (∫v in -yFine P Q.n G.bottom..P.R,NIAHighFrequency.rawTimeDensity p ell hell v X Y T)-
      actualASSpectralTerm p ell T X Y+
      (outerBoundary ell hell P p T X Y+namedOriginCycle P Q.n p T X Y)/(2*Real.pi:ℂ) := by
  rw [←actual_AS_weighted_source_dictionary]
  unfold actualOrdinarySpectralSum
  have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  linear_combination -h

end RWZ.SpectralContourCompletion
