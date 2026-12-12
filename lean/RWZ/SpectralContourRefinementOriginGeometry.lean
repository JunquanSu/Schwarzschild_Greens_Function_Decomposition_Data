import RWZ.SpectralContourRefinementOriginBlock

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

noncomputable def originBlockRegion {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} (G : OriginGridBlock Q) (σ : ℝ) : Set ℂ :=
  cellRect σ 0 (xFine P Q.n G.right) (yFine P Q.n G.bottom) (yFine P Q.n G.top)

def onOriginShell {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} (G : OriginGridBlock Q) (z : ℂ) : Prop :=
  |z.re|=xFine P Q.n G.right ∨ z.im=yFine P Q.n G.bottom ∨ z.im=yFine P Q.n G.top

/-- Whole origin block: actual outer region, correct closed bank, bounded
coordinate extent and no member of the conservative finite pole set. -/
theorem actual_origin_block_geometry {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} (G : OriginGridBlock Q)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {z : ℂ} (hz : z∈originBlockRegion G σ) :
    z∈outerBox P.R c ∧ 0 ≤ σ*z.re ∧ boxRadius z < P.ε+Q.h ∧ z∉P.F := by
  have hx := (actual_grid_strict_mono Q).1
  have hy := (actual_grid_strict_mono Q).2
  have hw : 0 ≤ xFine P Q.n G.right := P.ε_pos.le.trans G.right_ge
  have hh : yFine P Q.n G.bottom ≤ yFine P Q.n G.top := by
    linarith [G.bottom_le,G.top_ge,P.ε_pos]
  have hr := (cell_abs_real hσ (by norm_num : (0:ℝ) ≤ 0) hw hz).2
  have hzco := (cell_signed_coordinates hσ hw hh z).mp hz
  have hrad : boxRadius z < P.ε+Q.h := by
    apply max_lt
    · exact hr.trans_lt G.right_lt
    · apply abs_lt.mpr
      exact ⟨by linarith [G.bottom_gt,hzco.2.1],by linarith [G.top_lt,hzco.2.2]⟩
  have hright : xFine P Q.n G.right ≤ P.R := by
    have he := hx.monotone (show G.right ≤ Q.n+1 by have := G.right_le;omega)
    simpa only [xFine,affine_grid_end] using he
  have hbottom : -P.R ≤ yFine P Q.n G.bottom := by
    have he := hy.monotone (Nat.zero_le G.bottom)
    simpa only [yFine,affine_grid_zero] using he
  have htop : yFine P Q.n G.top ≤ c := by
    have he := hy.monotone (show G.top ≤ Q.n+1 by have := G.top_le;omega)
    simpa only [yFine,affine_grid_end] using he
  have hout := cell_inside_outer hσ (by norm_num : (0:ℝ) ≤ 0) hw hright hbottom hh htop hz
  refine ⟨hout.1,hout.2,hrad,?_⟩
  intro hF
  have hg := Q.origin_gap z hF
  linarith [Q.h_pos]

/-- Three shell sides are outside the ORIGINAL open origin cutout. -/
theorem actual_origin_shell_outside {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} (G : OriginGridBlock Q)
    {z : ℂ} (he : onOriginShell G z) : z∉originBox P.ε ∧ z≠0 := by
  have hno : z∉originBox P.ε := by
    intro ho
    rcases he with hr|hb|ht
    · have hh := ho.1
      rw [hr] at hh
      linarith [G.right_ge]
    · have hh := (abs_lt.mp ho.2).1
      rw [hb] at hh
      linarith [G.bottom_le]
    · have hh := (abs_lt.mp ho.2).2
      rw [ht] at hh
      linarith [G.top_ge]
  refine ⟨hno,?_⟩
  intro hz
  apply hno
  simp [hz,originBox,P.ε_pos]

/-- Actual physical source regularity on each shell side, DERIVED from
finite-set geometry, with no desired analytic or nonzero-W premise. -/
theorem actual_origin_shell_regular {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} (G : OriginGridBlock Q)
    (p : Parity) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) {z : ℂ}
    (hz : z∈originBlockRegion G σ) (he : onOriginShell G z) :
    AnalyticAt ℂ (integrand p ell hell σ T X Y) z := by
  have hg := actual_origin_block_geometry G hσ hz
  exact actual_integrand_analytic p ell hell hσ T X Y
    (actual_regular_off_finite_set ell hell P.exact_set p hσ hg.2.1 hg.1
      (actual_origin_shell_outside G he).1 hg.2.2.2)

end RWZ.SpectralContourRefinement
