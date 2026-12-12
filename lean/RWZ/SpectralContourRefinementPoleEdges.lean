import RWZ.SpectralContourRefinementPoleBlock

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

theorem actual_pole_block_regular {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} {k : ℂ} {σ : ℝ}
    (hk : k∈P.F) (hσ : σ=1 ∨ σ= -1) (hs : 0 < σ*k.re)
    (G : StrictPoleBlock Q k σ) (p : Parity) (T X Y : ℝ) {z : ℂ}
    (hz : z∈cellRect σ (xFine P Q.n G.left) (xFine P Q.n G.right)
      (yFine P Q.n G.bottom) (yFine P Q.n G.top)) (hne : z≠k) :
    AnalyticAt ℂ (integrand p ell hell σ T X Y) z := by
  have hx := (actual_grid_strict_mono Q).1
  have hy := (actual_grid_strict_mono Q).2
  have hw := actual_touch_rectangle_window Q hk hσ hs G.width_pos G.width_two
    G.height_pos G.height_two G.real_left G.real_right G.imag_bottom G.imag_top z hz
  have hno : z∉originBox P.ε := by
    intro ho
    have hd := (actual_windows_disjoint P Q.h_pos Q.origin_gap Q.pole_gap).1 k hk
    apply (Set.disjoint_left.mp hd) hw.1
    exact ⟨ho.1.trans (by linarith [Q.h_pos]),ho.2.trans (by linarith [Q.h_pos])⟩
  have hnf : z∉P.F := by
    intro hF
    have hg := Q.pole_gap z hF k hk hne
    have hd : boxDistance z k < 2*Q.h := hw.1
    linarith [Q.h_pos]
  have hout : z∈outerBox P.R c := by
    apply (cell_inside_outer hσ
      ((fine_bounds P Q.n).1 G.left (by have := G.width_pos;have := G.right_le;omega)).1
      (hx G.width_pos).le ?_
      ((fine_bounds P Q.n).2 G.bottom (by have := G.height_pos;have := G.top_le;omega)).1
      (hy G.height_pos).le ?_ hz).1
    · have he := hx.monotone (show G.right ≤ Q.n+1 by have := G.right_le;omega)
      simpa only [xFine,affine_grid_end] using he
    · have he := hy.monotone (show G.top ≤ Q.n+1 by have := G.top_le;omega)
      simpa only [yFine,affine_grid_end] using he
  exact actual_integrand_analytic p ell hell hσ T X Y
    (actual_regular_off_finite_set ell hell P.exact_set p hσ hw.2.le hout hno hnf)

theorem point_signed_real {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (r y : ℝ) :
    σ*(point σ r y).re=r := by rcases hσ with rfl|rfl <;> simp [point]

/-- True Bochner integrability of ALL four named rectangular edges.
Interior grid edges through an assigned pole value are never used here. -/
theorem actual_pole_block_four_integrable {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} {k : ℂ} {σ : ℝ}
    (hk : k∈P.F) (hσ : σ=1 ∨ σ= -1) (hs : 0 < σ*k.re)
    (G : StrictPoleBlock Q k σ) (p : Parity) (T X Y : ℝ) :
    let f := integrand p ell hell σ T X Y
    IntervalIntegrable (fun r => f (point σ r (yFine P Q.n G.bottom))) volume
      (xFine P Q.n G.left) (xFine P Q.n G.right) ∧
    IntervalIntegrable (fun r => f (point σ r (yFine P Q.n G.top))) volume
      (xFine P Q.n G.left) (xFine P Q.n G.right) ∧
    IntervalIntegrable (fun y => f (point σ (xFine P Q.n G.left) y)) volume
      (yFine P Q.n G.bottom) (yFine P Q.n G.top) ∧
    IntervalIntegrable (fun y => f (point σ (xFine P Q.n G.right) y)) volume
      (yFine P Q.n G.bottom) (yFine P Q.n G.top) := by
  dsimp only
  have hx := (actual_grid_strict_mono Q).1
  have hy := (actual_grid_strict_mono Q).2
  have hxx := (hx G.width_pos).le
  have hyy := (hy G.height_pos).le
  have hh (y : ℝ) (hym : y∈Set.Icc (yFine P Q.n G.bottom) (yFine P Q.n G.top))
      (hne : y≠k.im) :
      IntervalIntegrable (fun r => integrand p ell hell σ T X Y (point σ r y)) volume
        (xFine P Q.n G.left) (xFine P Q.n G.right) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hxx
    intro r hr
    have he : point σ r y≠k := by
      intro he
      exact hne (by simpa only [(point_components σ r y).2] using congrArg Complex.im he)
    exact ((actual_pole_block_regular hk hσ hs G p T X Y
      (point_mem_cell hσ hxx hyy hr hym) he).continuousAt.comp
      (f:=fun r : ℝ => point σ r y) (by unfold point;fun_prop : ContinuousAt (fun r : ℝ => point σ r y) r)).continuousWithinAt
  have hv (r : ℝ) (hrm : r∈Set.Icc (xFine P Q.n G.left) (xFine P Q.n G.right))
      (hne : r≠σ*k.re) :
      IntervalIntegrable (fun y => integrand p ell hell σ T X Y (point σ r y)) volume
        (yFine P Q.n G.bottom) (yFine P Q.n G.top) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hyy
    intro y hy'
    have he : point σ r y≠k := by
      intro he
      exact hne (by simpa only [point_signed_real hσ] using congrArg (fun z : ℂ => σ*z.re) he)
    exact ((actual_pole_block_regular hk hσ hs G p T X Y
      (point_mem_cell hσ hxx hyy hrm hy') he).continuousAt.comp
      (by unfold point;fun_prop : ContinuousAt (fun y : ℝ => point σ r y) y)).continuousWithinAt
  exact ⟨hh _ ⟨le_rfl,hyy⟩ (ne_of_lt G.imag_bottom),
    hh _ ⟨hyy,le_rfl⟩ (ne_of_gt G.imag_top),
    hv _ ⟨le_rfl,hxx⟩ (ne_of_lt G.real_left),hv _ ⟨hxx,le_rfl⟩ (ne_of_gt G.real_right)⟩

end RWZ.SpectralContourRefinement
