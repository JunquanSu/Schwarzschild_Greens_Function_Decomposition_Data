import RWZ.SpectralContourRefinementOriginJoin
import RWZ.SpectralContourRefinementResidueSum

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

/-- Same actual finite contour, now with TWO literal ordinary origin
three-edge shells. Ordinary strict-bank residues are already evaluated;
all axis/AS cycles and signed NIA restoration are still retained. -/
theorem actual_origin_shell_finite_identity {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    (hc : 0 < c) {P : ContourPlan ell hell c} {Q : Refinement P η}
    (G : OriginGridBlock Q) (p : Parity) (T X Y : ℝ) :
    (2*Real.pi:ℂ)*finiteBromwich p ell hell c hc P.R T X Y+
      outerBoundary ell hell P p T X Y+originHalfShell G p 1 T X Y+originHalfShell G p (-1) T X Y+
      (2*Real.pi:ℂ)*I*ordinaryResidueSum P p T X Y+retainedAxisCycles P Q.n p T X Y+
      I*(remainingCut ell hell P p T X Y+literalSignedRestoredCut P Q.n p T X Y)=0 := by
  have h := actual_ordinary_residue_finite_identity hc Q p T X Y
  rw [actual_named_origin_shells G p T X Y] at h
  linear_combination h

/-- Physical-only automatic geometry/finite-path facade. The bottom
cutoff and axis-row partition use the SAME actual touching-origin block. -/
theorem actual_finite_origin_rectangle_assembly (ell : ℕ) (hell : 2 ≤ ell)
    (c : ℝ) (hc : 0 < c) (M η : ℝ) (hη : 0 < η) :
    ∃ (P : ContourPlan ell hell c) (Q : Refinement P η) (G : OriginGridBlock Q),
      M < P.R ∧ P.ε < η ∧ 0 < -(yFine P Q.n G.bottom) ∧
      -(yFine P Q.n G.bottom) ≤ P.ε+2*Q.h ∧
      ∀ (p : Parity) (T X Y : ℝ),
        (2*Real.pi:ℂ)*finiteBromwich p ell hell c hc P.R T X Y+
          outerBoundary ell hell P p T X Y+originHalfShell G p 1 T X Y+originHalfShell G p (-1) T X Y+
          (2*Real.pi:ℂ)*I*ordinaryResidueSum P p T X Y+retainedAxisCycles P Q.n p T X Y+
          I*(remainingCut ell hell P p T X Y+literalSignedRestoredCut P Q.n p T X Y)=0 := by
  obtain ⟨P,Q,hR,hε⟩ := actual_refinement_exists ell hell c hc M η hη
  obtain ⟨G⟩ := actual_origin_grid_block Q
  have hg := actual_origin_bottom_cutoff G
  exact ⟨P,Q,G,hR,hε,hg.2.2.1,hg.2.2.2.2.2,
    fun p T X Y => actual_origin_shell_finite_identity hc G p T X Y⟩

end RWZ.SpectralContourRefinement
