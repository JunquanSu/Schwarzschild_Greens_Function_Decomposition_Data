import RWZ.SpectralContourRefinementNamed

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

noncomputable def strictBlockRegion {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} {k : ℂ} {σ : ℝ}
    (G : StrictPoleBlock Q k σ) : Set ℂ :=
  cellRect σ (xFine P Q.n G.left) (xFine P Q.n G.right)
    (yFine P Q.n G.bottom) (yFine P Q.n G.top)

/-- WHOLE block belongs to the finite physical bank region outside the
origin. This is geometry only, independent of T,X,Y and local pole disks. -/
theorem actual_strict_block_bank_region {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} {k : ℂ} {σ : ℝ}
    (hk : k∈P.F) (hσ : σ=1 ∨ σ= -1) (hs : 0 < σ*k.re)
    (G : StrictPoleBlock Q k σ) :
    ∀ z∈strictBlockRegion G,z∈outerBox P.R c ∧ z∉originBox P.ε ∧ 0 < σ*z.re := by
  have hx := (actual_grid_strict_mono Q).1
  have hy := (actual_grid_strict_mono Q).2
  intro z hz
  have hw := actual_touch_rectangle_window Q hk hσ hs G.width_pos G.width_two
    G.height_pos G.height_two G.real_left G.real_right G.imag_bottom G.imag_top z hz
  have hno : z∉originBox P.ε := by
    intro ho
    have hd := (actual_windows_disjoint P Q.h_pos Q.origin_gap Q.pole_gap).1 k hk
    apply (Set.disjoint_left.mp hd) hw.1
    exact ⟨ho.1.trans (by linarith [Q.h_pos]),ho.2.trans (by linarith [Q.h_pos])⟩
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
  exact ⟨hout,hno,hw.2⟩

/-- The rectangle contains exactly ONE member of the actual finite set,
INCLUDING its center. Other finite Laurent principal parts are therefore
analytic on the whole block; that analytic consumer is proved elsewhere. -/
theorem actual_strict_block_single_center {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} {k : ℂ} {σ : ℝ}
    (hk : k∈P.F) (hσ : σ=1 ∨ σ= -1) (hs : 0 < σ*k.re)
    (G : StrictPoleBlock Q k σ) :
    ∀ z∈strictBlockRegion G,(z∈P.F ↔ z=k) := by
  intro z hz
  constructor
  · intro hF
    by_contra hne
    have hw := actual_touch_rectangle_window Q hk hσ hs G.width_pos G.width_two
      G.height_pos G.height_two G.real_left G.real_right G.imag_bottom G.imag_top z hz
    have hd : boxDistance z k < 2*Q.h := hw.1
    have hg := Q.pole_gap z hF k hk hne
    linarith [Q.h_pos]
  · rintro rfl
    exact hk

theorem strict_block_center_mem {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} {k : ℂ} {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) (G : StrictPoleBlock Q k σ) : k∈strictBlockRegion G := by
  exact (cell_signed_coordinates hσ ((actual_grid_strict_mono Q).1 G.width_pos).le
    ((actual_grid_strict_mono Q).2 G.height_pos).le k).mpr
    ⟨⟨G.real_left.le,G.real_right.le⟩,G.imag_bottom.le,G.imag_top.le⟩

/-- Actual production geometry for a GLOBAL principal-removal consumer.
No T/X/Y-dependent local ball, pole simplicity or desired analytic input.
The SAME connected finite contour and signed restored cut are retained. -/
theorem actual_global_removal_ready_finite_geometry (ell : ℕ) (hell : 2 ≤ ell)
    (c : ℝ) (hc : 0 < c) (M η : ℝ) (hη : 0 < η) :
    ∃ (P : ContourPlan ell hell c) (Q : Refinement P η),M < P.R ∧ P.ε < η ∧
      (∀ k∈P.F,∀ σ : ℝ,σ=1 ∨ σ= -1 → 0 < σ*k.re →
        ∃ G : StrictPoleBlock Q k σ,
          (∀ z∈strictBlockRegion G,z∈outerBox P.R c ∧ z∉originBox P.ε ∧ 0 < σ*z.re) ∧
          (∀ z∈strictBlockRegion G,(z∈P.F ↔ z=k))) ∧
      ∀ (p : Parity) (T X Y : ℝ),
        (2*Real.pi:ℂ)*finiteBromwich p ell hell c hc P.R T X Y+
          outerBoundary ell hell P p T X Y+namedOriginCycle P Q.n p T X Y+
          (∑ k∈P.F,namedPoleCycle P Q.n k p T X Y)+
          I*(remainingCut ell hell P p T X Y+literalSignedRestoredCut P Q.n p T X Y)=0 := by
  obtain ⟨P,Q,hR,hε⟩ := actual_refinement_exists ell hell c hc M η hη
  refine ⟨P,Q,hR,hε,?_,?_⟩
  · intro k hk σ hσ hs
    obtain ⟨G⟩ := actual_strict_pole_block Q hk hσ hs
    exact ⟨G,actual_strict_block_bank_region hk hσ hs G,
      actual_strict_block_single_center hk hσ hs G⟩
  · exact fun p T X Y => actual_literal_named_finite_identity hc Q p T X Y

end RWZ.SpectralContourRefinement
