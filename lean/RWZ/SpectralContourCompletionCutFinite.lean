import RWZ.SpectralContourCompletionCutPartition

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement
open scoped Topology Interval BigOperators

/-- ONE connected finite contour with the WHOLE ordinary full cut,
explicit axial-cycle minus gap correction, ordinary residues and origin.
No component, small arc or AS contribution has been sent to a limit. -/
theorem actual_complete_cut_finite_identity {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    (hc : 0<c) {P : ContourPlan ell hell c} (Q : Refinement P η)
    (p : Parity) (T X Y : ℝ) {B : ℕ} (hB : B≤Q.n+1)
    (he : LowerOriginEndpoint P Q.n B) :
    (2*Real.pi:ℂ)*finiteBromwich p ell hell c hc P.R T X Y+
      outerBoundary ell hell P p T X Y+namedOriginCycle P Q.n p T X Y+
      (2*Real.pi:ℂ)*I*ordinaryResidueSum P p T X Y+
      retainedAxisCycles P Q.n p T X Y-I*(∑k∈retainedAxisPoints P,actualAxisGapCut Q p T X Y k)-
      (2*Real.pi:ℂ)*(∫v in -yFine P Q.n B..P.R,NIAHighFrequency.rawTimeDensity p ell hell v X Y T)=0 := by
  have h := actual_ordinary_residue_finite_identity hc Q p T X Y
  rw [←actual_termwise_NIA_restoration P Q.n p T X Y] at h
  have hr := actual_full_fine_cut_restoration Q p T X Y hB he
  have hn := actual_oriented_full_cut_integral p ell hell T X Y (-yFine P Q.n B) P.R
  linear_combination h-I*hr-hn

/-- Physical integrand and automatically derived positive origin
cutoff. Only the existing actual refinement is supplied as geometry;
all ordinary cut integrability and every restoration identity are proved. -/
theorem actual_complete_cut_finite_assembly {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    (hc : 0<c) {P : ContourPlan ell hell c} (Q : Refinement P η)
    (p : Parity) (T X Y : ℝ) :
    ∃ B : ℕ,B≤Q.n ∧ LowerOriginEndpoint P Q.n B ∧
      0< -yFine P Q.n B ∧ -yFine P Q.n B<P.ε+Q.h ∧
      (2*Real.pi:ℂ)*finiteBromwich p ell hell c hc P.R T X Y+
        outerBoundary ell hell P p T X Y+namedOriginCycle P Q.n p T X Y+
        (2*Real.pi:ℂ)*I*ordinaryResidueSum P p T X Y+
        retainedAxisCycles P Q.n p T X Y-I*(∑k∈retainedAxisPoints P,actualAxisGapCut Q p T X Y k)-
        (2*Real.pi:ℂ)*(∫v in -yFine P Q.n B..P.R,NIAHighFrequency.rawTimeDensity p ell hell v X Y T)=0 := by
  obtain ⟨B,hB,he,hpos,hsmall⟩ := actual_lower_cut_endpoint Q
  exact ⟨B,hB,he,hpos,hsmall,actual_complete_cut_finite_identity hc Q p T X Y (by omega) he⟩

/-- Physical-only finite facade, deriving all plan, refinement and
cutoff geometry. Axis/AS cycles and origin are still explicitly retained. -/
theorem actual_physical_complete_cut_assembly (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (M η : ℝ) (hη : 0<η) :
    ∃ (P : ContourPlan ell hell c) (Q : Refinement P η) (B : ℕ),
      M<P.R ∧ P.ε<η ∧ B≤Q.n ∧ LowerOriginEndpoint P Q.n B ∧
      0< -yFine P Q.n B ∧ -yFine P Q.n B<P.ε+Q.h ∧
      ∀ (p : Parity) (T X Y : ℝ),
        (2*Real.pi:ℂ)*finiteBromwich p ell hell c hc P.R T X Y+
          outerBoundary ell hell P p T X Y+namedOriginCycle P Q.n p T X Y+
          (2*Real.pi:ℂ)*I*ordinaryResidueSum P p T X Y+
          retainedAxisCycles P Q.n p T X Y-I*(∑k∈retainedAxisPoints P,actualAxisGapCut Q p T X Y k)-
          (2*Real.pi:ℂ)*(∫v in -yFine P Q.n B..P.R,NIAHighFrequency.rawTimeDensity p ell hell v X Y T)=0 := by
  obtain ⟨P,Q,hR,hε⟩ := actual_refinement_exists ell hell c hc M η hη
  obtain ⟨B,hB,he,hpos,hsmall⟩ := actual_lower_cut_endpoint Q
  exact ⟨P,Q,B,hR,hε,hB,he,hpos,hsmall,fun p T X Y =>
    actual_complete_cut_finite_identity hc Q p T X Y (by omega) he⟩

end RWZ.SpectralContourCompletion
