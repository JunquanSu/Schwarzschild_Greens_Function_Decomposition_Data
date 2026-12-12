import RWZ.SpectralContourRefinementOriginEdges

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

/-- Explicit Euclidean bound; the coordinate-box extent is not silently
used as an equal Euclidean radius. -/
theorem actual_origin_block_norm {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} (G : OriginGridBlock Q)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {z : ℂ} (hz : z∈originBlockRegion G σ) :
    ‖z‖ < 2*(P.ε+Q.h) := by
  have hr := (actual_origin_block_geometry G hσ hz).2.2.1
  have h1 : |z.re| < P.ε+Q.h := (le_max_left _ _).trans_lt hr
  have h2 : |z.im| < P.ε+Q.h := (le_max_right _ _).trans_lt hr
  have hn := Complex.norm_le_abs_re_add_abs_im z
  linarith

noncomputable def originHalfShell {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} (G : OriginGridBlock Q)
    (p : Parity) (σ T X Y : ℝ) : ℂ :=
  hEdge (integrand p ell hell σ T X Y) σ 0 (xFine P Q.n G.right) (yFine P Q.n G.bottom)-
    hEdge (integrand p ell hell σ T X Y) σ 0 (xFine P Q.n G.right) (yFine P Q.n G.top)+
    ((σ:ℂ)*I)*vEdge (integrand p ell hell σ T X Y) σ (xFine P Q.n G.right)
      (yFine P Q.n G.bottom) (yFine P Q.n G.top)

theorem actual_origin_discrete_shell {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} (G : OriginGridBlock Q)
    (p : Parity) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) :
    let H := meshH (integrand p ell hell σ T X Y) σ (xFine P Q.n) (yFine P Q.n)
    let V := meshV (integrand p ell hell σ T X Y) σ (xFine P Q.n) (yFine P Q.n)
    componentHalfCycle P Q.n (originMark P Q.n σ) p σ T X Y=
      (∑ i∈range (Q.n+1),stepMark 0 G.right i*(H i G.bottom-H i G.top))+
      ((σ:ℂ)*I)*(∑ j∈range (Q.n+1),stepMark G.bottom G.top j*V G.right j) := by
  dsimp only
  unfold componentHalfCycle
  rw [exclusion_congr_cells _ _ _
    (fun i j => stepMark 0 G.right i*stepMark G.bottom G.top j) _ _ _
    (fun i hi j hj => origin_mark_block G hσ hi hj)]
  rw [block_exclusion_boundary _ _ _ _ 0 _ _ _ G.right_pos G.right_le G.height_pos G.top_le]
  simp only [if_neg (Nat.ne_of_gt G.bottom_pos),ite_true,sub_zero]

/-- Native finite joining uses the genuine ordinary L1 of every full
side. It introduces no missing axial segment or equality of bank germs. -/
theorem actual_origin_half_shell_join {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} (G : OriginGridBlock Q)
    (p : Parity) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) :
    componentHalfCycle P Q.n (originMark P Q.n σ) p σ T X Y=originHalfShell G p σ T X Y := by
  have hi := actual_origin_three_integrable G p hσ T X Y
  dsimp only at hi
  have hz : xFine P Q.n 0=0 := affine_grid_zero 0 P.R Q.n
  have h0 : IntervalIntegrable
      (fun r => integrand p ell hell σ T X Y (point σ r (yFine P Q.n G.bottom))) volume
        (xFine P Q.n 0) (xFine P Q.n G.right) := by rw [hz];exact hi.1
  have h1 : IntervalIntegrable
      (fun r => integrand p ell hell σ T X Y (point σ r (yFine P Q.n G.top))) volume
        (xFine P Q.n 0) (xFine P Q.n G.right) := by rw [hz];exact hi.2.1
  have h := actual_origin_discrete_shell G p hσ T X Y
  dsimp only [meshH,meshV] at h
  simp_rw [mul_sub,Finset.sum_sub_distrib] at h
  simp only [hEdge,vEdge] at h
  rw [step_integral_join _ (actual_grid_strict_mono Q).1.monotone _ _ _ (Nat.zero_le G.right)
      (by have := G.right_le;omega) _ h0,
    step_integral_join _ (actual_grid_strict_mono Q).1.monotone _ _ _ (Nat.zero_le G.right)
      (by have := G.right_le;omega) _ h1,
    step_integral_join _ (actual_grid_strict_mono Q).2.monotone _ _ _ G.height_pos.le
      (by have := G.top_le;omega) _ hi.2.2,hz] at h
  exact h

/-- SAME literal named origin chain = TWO ordinary bank rectangle shells.
The axial side is deliberately absent on EACH sheet. -/
theorem actual_named_origin_shells {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} (G : OriginGridBlock Q)
    (p : Parity) (T X Y : ℝ) :
    namedOriginCycle P Q.n p T X Y=originHalfShell G p 1 T X Y+originHalfShell G p (-1) T X Y := by
  unfold namedOriginCycle
  rw [actual_origin_half_shell_join G p (Or.inl rfl) T X Y,
    actual_origin_half_shell_join G p (Or.inr rfl) T X Y]

end RWZ.SpectralContourRefinement
