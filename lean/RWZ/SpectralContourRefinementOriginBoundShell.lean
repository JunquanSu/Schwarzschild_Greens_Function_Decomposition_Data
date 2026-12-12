import RWZ.SpectralContourRefinementOriginBoundWindow

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

private theorem half_shell_norm_le {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} (G : OriginGridBlock Q)
    (p : Parity) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y K : ℝ)
    (hK : 0≤K)
    (hb : ∀ z∈originBlockRegion G σ, onOriginShell G z → ‖integrand p ell hell σ T X Y z‖≤K) :
    ‖originHalfShell G p σ T X Y‖≤4*K*(P.ε+Q.h) := by
  have hx : 0≤xFine P Q.n G.right := P.ε_pos.le.trans G.right_ge
  have hy : yFine P Q.n G.bottom≤yFine P Q.n G.top :=
    ((actual_grid_strict_mono Q).2 G.height_pos).le
  have hh (y : ℝ) (hym : y∈Icc (yFine P Q.n G.bottom) (yFine P Q.n G.top))
      (hye : y=yFine P Q.n G.bottom ∨ y=yFine P Q.n G.top) :
      ‖hEdge (integrand p ell hell σ T X Y) σ 0 (xFine P Q.n G.right) y‖≤K*xFine P Q.n G.right := by
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=0) (b:=xFine P Q.n G.right) (f:=fun r=>integrand p ell hell σ T X Y (point σ r y)) (C:=K) (by
        intro r hr
        rw [uIoc_of_le hx] at hr
        have hp := point_mem_cell hσ hx hy ⟨hr.1.le,hr.2⟩ hym
        apply hb _ hp
        rcases hye with hB|hV
        · exact Or.inr (Or.inl (by simpa only [(point_components σ r y).2] using hB))
        · exact Or.inr (Or.inr (by simpa only [(point_components σ r y).2] using hV)))
    simpa only [hEdge,sub_zero,abs_of_nonneg hx] using hn
  have hB := hh _ ⟨le_rfl,hy⟩ (Or.inl rfl)
  have hV := hh _ ⟨hy,le_rfl⟩ (Or.inr rfl)
  have hR : ‖vEdge (integrand p ell hell σ T X Y) σ (xFine P Q.n G.right)
      (yFine P Q.n G.bottom) (yFine P Q.n G.top)‖≤K*(yFine P Q.n G.top-yFine P Q.n G.bottom) := by
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=yFine P Q.n G.bottom) (b:=yFine P Q.n G.top)
      (f:=fun y=>integrand p ell hell σ T X Y (point σ (xFine P Q.n G.right) y)) (C:=K) (by
        intro y hym
        rw [uIoc_of_le hy] at hym
        have hp := point_mem_cell hσ hx hy ⟨hx,le_rfl⟩ ⟨hym.1.le,hym.2⟩
        apply hb _ hp
        apply Or.inl
        rw [(point_components σ (xFine P Q.n G.right) y).1,abs_mul]
        have ha : |σ|=1 := by rcases hσ with rfl|rfl <;> norm_num
        rw [ha,one_mul,abs_of_nonneg hx])
    simpa only [vEdge,abs_of_nonneg (sub_nonneg.mpr hy)] using hn
  have hsig : ‖(σ:ℂ)*I‖=1 := by rcases hσ with rfl|rfl <;> norm_num
  have hnorm : ‖originHalfShell G p σ T X Y‖≤
      2*K*xFine P Q.n G.right+K*(yFine P Q.n G.top-yFine P Q.n G.bottom) := by
    unfold originHalfShell
    calc
      _ ≤ ‖hEdge (integrand p ell hell σ T X Y) σ 0 (xFine P Q.n G.right) (yFine P Q.n G.bottom)‖+
          ‖hEdge (integrand p ell hell σ T X Y) σ 0 (xFine P Q.n G.right) (yFine P Q.n G.top)‖+
          ‖((σ:ℂ)*I)*vEdge (integrand p ell hell σ T X Y) σ (xFine P Q.n G.right)
            (yFine P Q.n G.bottom) (yFine P Q.n G.top)‖ := (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)
      _ ≤ K*xFine P Q.n G.right+K*xFine P Q.n G.right+K*(yFine P Q.n G.top-yFine P Q.n G.bottom) := by
        rw [norm_mul,hsig,one_mul]
        exact add_le_add (add_le_add hB hV) hR
      _ = _ := by ring
  have hwidth : K*xFine P Q.n G.right≤K*(P.ε+Q.h) := mul_le_mul_of_nonneg_left G.right_lt.le hK
  have hheight : K*(yFine P Q.n G.top-yFine P Q.n G.bottom)≤K*(2*(P.ε+Q.h)) :=
    mul_le_mul_of_nonneg_left (by linarith [G.top_lt,G.bottom_gt]) hK
  linarith

/-- Physical-only radius and constant for the SAME literal origin chain.
Only the FULL Green family is bounded; no split component is discarded. -/
theorem actual_named_origin_cycle_bound (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) :
    ∃ ρ C : ℝ, 0<ρ ∧ 0<C ∧ ∀ {c η : ℝ} {P : ContourPlan ell hell c}
      {Q : Refinement P η} (_G : OriginGridBlock Q), P.ε+2*Q.h<ρ →
        ‖namedOriginCycle P Q.n p T X Y‖≤C*(P.ε+Q.h) := by
  obtain ⟨r,K,hr,_,hK,hw⟩ := actual_full_integrand_origin_window p ell hell T X Y
  refine ⟨r/2,8*K,half_pos hr,by positivity,?_⟩
  intro c η P Q G hsmall
  have hh (σ : ℝ) (hσ : σ=1 ∨ σ= -1) :
      ‖originHalfShell G p σ T X Y‖≤4*K*(P.ε+Q.h) := by
    apply half_shell_norm_le G p hσ T X Y K hK.le
    intro z hz he
    have hg := actual_origin_block_geometry G hσ hz
    have hn := actual_origin_block_norm G hσ hz
    have hrz : ‖z‖≤r := by linarith [Q.h_pos]
    exact hw σ hσ z (actual_origin_shell_outside G he).2 hrz hg.2.1
  rw [actual_named_origin_shells G p T X Y]
  calc
    _ ≤ ‖originHalfShell G p 1 T X Y‖+‖originHalfShell G p (-1) T X Y‖ := norm_add_le _ _
    _ ≤ 4*K*(P.ε+Q.h)+4*K*(P.ε+Q.h) := add_le_add (hh 1 (Or.inl rfl)) (hh (-1) (Or.inr rfl))
    _ = _ := by ring

end RWZ.SpectralContourRefinement
