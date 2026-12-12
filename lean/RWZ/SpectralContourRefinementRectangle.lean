import RWZ.SpectralContourRefinementBlock

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

theorem cell_signed_coordinates {σ a b u v : ℝ} (hσ : σ=1 ∨ σ= -1)
    (hab : a ≤ b) (huv : u ≤ v) (k : ℂ) :
    k∈cellRect σ a b u v ↔ (a ≤ σ*k.re ∧ σ*k.re ≤ b) ∧ (u ≤ k.im ∧ k.im ≤ v) := by
  change (k.re∈Set.uIcc _ _ ∧ k.im∈Set.uIcc _ _) ↔ _
  rw [Set.uIcc_of_le huv]
  rcases hσ with rfl|rfl
  · simp [Set.uIcc_of_le hab]
  · simp only [neg_one_mul,Set.uIcc_of_ge (neg_le_neg hab),Set.mem_Icc]
    constructor <;> rintro ⟨⟨h1,h2⟩,h3⟩ <;> exact ⟨⟨by linarith,by linarith⟩,h3⟩

theorem actual_grid_strict_mono {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η) :
    StrictMono (xFine P Q.n) ∧ StrictMono (yFine P Q.n) := by
  constructor
  · apply strictMono_nat_of_lt_succ
    intro i
    linarith [((fine_steps P Q.fine).1 i).1]
  · apply strictMono_nat_of_lt_succ
    intro j
    linarith [((fine_steps P Q.fine).2 j).1]

/-- Exact closed-cell touch rectangle of each actual STRICT-bank point.
This retains all adjacent cells when the point lies on a grid line. -/
theorem actual_strict_bank_touch_rectangle {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η)
    {k : ℂ} (hk : k∈P.F) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (hs : 0 < σ*k.re) :
    ∃ L U B V : ℕ,L < U ∧ U ≤ Q.n+1 ∧ U ≤ L+2 ∧ B < V ∧ V ≤ Q.n+1 ∧ V ≤ B+2 ∧
      xFine P Q.n L < σ*k.re ∧ σ*k.re < xFine P Q.n U ∧
      yFine P Q.n B < k.im ∧ k.im < yFine P Q.n V ∧
      ∀ i < Q.n+1,∀ j < Q.n+1,
        (k∈fineCell P Q.n σ i j ↔ (L ≤ i ∧ i < U) ∧ (B ≤ j ∧ j < V)) := by
  have hnorm : σ*k.re=|k.re| := by
    rcases hσ with rfl|rfl
    · simp only [one_mul] at hs ⊢
      exact (abs_of_pos hs).symm
    · simp only [neg_one_mul] at hs ⊢
      rw [abs_of_neg (by linarith)]
  have hm := P.margin k hk
  have hx0 : xFine P Q.n 0 < σ*k.re := by simpa [xFine,affine_grid_zero] using hs
  have hx1 : σ*k.re < xFine P Q.n (Q.n+1) := by
    rw [xFine,affine_grid_end,hnorm]
    linarith [P.δ_pos]
  have hy0 : yFine P Q.n 0 < k.im := by rw [yFine,affine_grid_zero];linarith [P.δ_pos]
  have hy1 : k.im < yFine P Q.n (Q.n+1) := by rw [yFine,affine_grid_end];linarith [P.δ_pos]
  obtain ⟨L,U,hLU,hUn,hU2,hL,hU,hix⟩ :=
    strict_grid_touch_block _ (actual_grid_strict_mono Q).1 Q.n hx0 hx1
  obtain ⟨B,V,hBV,hVn,hV2,hB,hV,hjy⟩ :=
    strict_grid_touch_block _ (actual_grid_strict_mono Q).2 Q.n hy0 hy1
  refine ⟨L,U,B,V,hLU,hUn,hU2,hBV,hVn,hV2,hL,hU,hB,hV,?_⟩
  intro i hi j hj
  change k∈cellRect _ _ _ _ _ ↔ _
  rw [cell_signed_coordinates hσ ((fine_bounds P Q.n).1 i hi).2.1
    ((fine_bounds P Q.n).2 j hj).2.1,hix i hi,hjy j hj]

/-- The actual outer rectangle of a touching block is wholly inside its
separated pole window and in the SAME strict bank. -/
theorem actual_touch_rectangle_window {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η)
    {k : ℂ} (hk : k∈P.F) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (hs : 0 < σ*k.re)
    {L U B V : ℕ} (hLU : L < U) (hU2 : U ≤ L+2) (hBV : B < V) (hV2 : V ≤ B+2)
    (hL : xFine P Q.n L < σ*k.re) (hU : σ*k.re < xFine P Q.n U)
    (hB : yFine P Q.n B < k.im) (hV : k.im < yFine P Q.n V) :
    (∀ z∈cellRect σ (xFine P Q.n L) (xFine P Q.n U) (yFine P Q.n B) (yFine P Q.n V),
      z∈poleWindow k Q.h ∧ 0 < σ*z.re) := by
  have hx := (actual_grid_strict_mono Q).1
  have hy := (actual_grid_strict_mono Q).2
  have hxw : xFine P Q.n U-xFine P Q.n L < 2*Q.h := by
    have hm := hx.monotone hU2
    have h1 := ((fine_steps P Q.fine).1 L).2
    have h2 := ((fine_steps P Q.fine).1 (L+1)).2
    simp only [Nat.add_assoc] at h2
    linarith
  have hyw : yFine P Q.n V-yFine P Q.n B < 2*Q.h := by
    have hm := hy.monotone hV2
    have h1 := ((fine_steps P Q.fine).2 B).2
    have h2 := ((fine_steps P Q.fine).2 (B+1)).2
    simp only [Nat.add_assoc] at h2
    linarith
  have hkt := (cell_signed_coordinates hσ (hx hLU).le (hy hBV).le k).mpr
    ⟨⟨hL.le,hU.le⟩,hB.le,hV.le⟩
  have hkn : k.re≠0 := by intro he; simp [he] at hs
  have hnorm : σ*k.re=|k.re| := by
    rcases hσ with rfl|rfl
    · simp only [one_mul] at hs ⊢; exact (abs_of_pos hs).symm
    · simp only [neg_one_mul] at hs ⊢;rw [abs_of_neg (by linarith)]
  have hgap := Q.axis_gap k hk hkn
  rw [←hnorm] at hgap
  intro z hz
  have hd := cell_coordinate_span hσ (hx hLU).le (hy hBV).le hz hkt
  have hzr := ((cell_signed_coordinates hσ (hx hLU).le (hy hBV).le z).mp hz).1.1
  exact ⟨max_lt (hd.1.trans_lt hxw) (hd.2.trans_lt hyw),by linarith [Q.h_pos]⟩

end RWZ.SpectralContourRefinement
