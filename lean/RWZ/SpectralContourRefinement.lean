import RWZ.SpectralContourRefinementIdentity
import RWZ.SpectralContourRefinementHoles
import RWZ.SpectralContourRefinementRetained
import RWZ.SpectralContourRefinementLoops

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

/-- Only constructed finite geometry; no analytic/Cauchy/W conclusion
or physical amplitude is a field of this structure. -/
structure Refinement {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (η : ℝ) where
  n : ℕ
  h : ℝ
  h_pos : 0<h
  h_lt : h<η
  fine : Fine P h n
  origin_gap : ∀ k∈P.F,P.ε+16*h≤boxRadius k
  pole_gap : ∀ k∈P.F,∀ l∈P.F,k≠l→16*h≤boxDistance k l
  axis_gap : ∀ k∈P.F,k.re≠0→16*h≤|k.re|

/-- Nonvacuous physical-only constructor for every requested fine scale.
It retains the exact actual possible set including polar AS. -/
theorem actual_refinement_exists (ell : ℕ) (hell : 2≤ell) (c : ℝ) (hc : 0<c)
    (M η : ℝ) (hη : 0<η) : ∃ (P : ContourPlan ell hell c) (_Q : Refinement P η),
    M<P.R ∧ P.ε<η := by
  obtain ⟨P,hR,hε,hg⟩ := actual_good_plan_exists ell hell c hc M η hη
  obtain ⟨h,hh,hhη,ho,hp,ha⟩ := actual_separation_scale P hg hη
  obtain ⟨n,hn⟩ := actual_fine_exists P hh
  exact ⟨P,⟨n,h,hh,hhη,hn,ho,hp,ha⟩,hR,hε⟩

/-- Main bounded physical facade: SAME literal finite contour, automatic
arbitrarily fine coordinates, separated local deleted-cell supports, and
exact coarse/fine cut restoration. Every boundary term is retained. -/
theorem actual_arbitrarily_fine_separated_identity (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (M η : ℝ) (hη : 0<η) :
    ∃ (P : ContourPlan ell hell c) (Q : Refinement P η), M<P.R ∧ P.ε<η ∧
    (∀ k∈P.F,Disjoint (poleWindow k Q.h) (originBox (P.ε+2*Q.h))) ∧
    (∀ k∈P.F,∀ l∈P.F,k≠l→Disjoint (poleWindow k Q.h) (poleWindow l Q.h)) ∧
    (∀ (σ : ℝ),σ=1 ∨ σ= -1 → ∀ i<Q.n+1,∀ j<Q.n+1,
      meshWeight P.F P.ε σ (xFine P Q.n) (yFine P Q.n) i j=0 →
      (∀ z∈cellRect σ (xFine P Q.n i) (xFine P Q.n (i+1)) (yFine P Q.n j) (yFine P Q.n (j+1)),z∈originBox (P.ε+2*Q.h)) ∨
      ∃ k∈P.F,∀ z∈cellRect σ (xFine P Q.n i) (xFine P Q.n (i+1)) (yFine P Q.n j) (yFine P Q.n (j+1)),z∈poleWindow k Q.h) ∧
    (∀ (p : Parity) (T X Y : ℝ),
      (2*Real.pi:ℂ)*finiteBromwich p ell hell c hc P.R T X Y+
        outerBoundary ell hell P p T X Y+fineExcludedLoops P Q.n p T X Y+
        I*fineRemainingCut P Q.n p T X Y=0 ∧
      excludedLoops ell hell P p T X Y-fineExcludedLoops P Q.n p T X Y=
        I*(fineRemainingCut P Q.n p T X Y-remainingCut ell hell P p T X Y)) := by
  obtain ⟨P,Q,hR,hε⟩ := actual_refinement_exists ell hell c hc M η hη
  have hd := actual_windows_disjoint P Q.h_pos Q.origin_gap Q.pole_gap
  refine ⟨P,Q,hR,hε,hd.1,hd.2,?_,?_⟩
  · intro σ hσ i hi j hj hm
    exact actual_deleted_cell_localization P Q.fine Q.h_pos hσ hi hj hm
  · intro p T X Y
    exact ⟨actual_fine_plan_spectral_identity ell hell c hc P Q.fine p T X Y,
      actual_coarse_fine_boundary_difference ell hell c hc P Q.fine p T X Y⟩

end RWZ.SpectralContourRefinement
