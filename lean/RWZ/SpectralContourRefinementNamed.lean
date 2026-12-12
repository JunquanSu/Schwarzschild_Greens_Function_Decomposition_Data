import RWZ.SpectralContourRefinementAxisBlock

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

/-- The refinement also consumes a given actual physical plan, e.g. a
later radius-sequence plan, without reselecting its outer radius. -/
theorem actual_refinement_for_plan {ell : ℕ} {hell : 2 ≤ ell} {c : ℝ}
    (P : ContourPlan ell hell c) (hg : P.ε∉PhysicalContourRadii.badLevels ell hell)
    {η : ℝ} (hη : 0 < η) : Nonempty (Refinement P η) := by
  obtain ⟨h,hh,hhη,ho,hp,ha⟩ := actual_separation_scale P hg hη
  obtain ⟨n,hn⟩ := actual_fine_exists P hh
  exact ⟨⟨n,h,hh,hhη,hn,ho,hp,ha⟩⟩

/-- Physical-only global finite facade. ALL removed points are named;
strict-bank cycles are actual enclosing rectangles, axial ones retain
two bank half-shells; common-partition restoration is explicitly signed. -/
theorem actual_arbitrarily_fine_named_identity (ell : ℕ) (hell : 2 ≤ ell)
    (c : ℝ) (hc : 0 < c) (M η : ℝ) (hη : 0 < η) :
    ∃ (P : ContourPlan ell hell c) (Q : Refinement P η),M < P.R ∧ P.ε < η ∧
      (∀ k∈P.F,∀ σ : ℝ,σ=1 ∨ σ= -1 → 0 < σ*k.re → Nonempty (StrictPoleBlock Q k σ)) ∧
      (∀ k∈P.F,k.re=0 → Nonempty (AxisPoleBlock Q k)) ∧
      ∀ (p : Parity) (T X Y : ℝ),
        (2*Real.pi:ℂ)*finiteBromwich p ell hell c hc P.R T X Y+
          outerBoundary ell hell P p T X Y+namedOriginCycle P Q.n p T X Y+
          (∑ k∈P.F,namedPoleCycle P Q.n k p T X Y)+
          I*(remainingCut ell hell P p T X Y+literalSignedRestoredCut P Q.n p T X Y)=0 ∧
        excludedLoops ell hell P p T X Y-namedOriginCycle P Q.n p T X Y-
          (∑ k∈P.F,namedPoleCycle P Q.n k p T X Y)=I*literalSignedRestoredCut P Q.n p T X Y := by
  obtain ⟨P,Q,hR,hε⟩ := actual_refinement_exists ell hell c hc M η hη
  refine ⟨P,Q,hR,hε,?_,?_,?_⟩
  · intro k hk σ hσ hs
    exact actual_strict_pole_block Q hk hσ hs
  · intro k hk hr
    exact actual_axis_pole_block Q hk hr
  · intro p T X Y
    exact ⟨actual_literal_named_finite_identity hc Q p T X Y,
      actual_literal_coarse_named_restoration hc Q p T X Y⟩

end RWZ.SpectralContourRefinement
