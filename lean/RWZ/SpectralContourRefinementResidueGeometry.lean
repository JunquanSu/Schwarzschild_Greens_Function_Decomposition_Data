import RWZ.SpectralContourRefinementRegion
import RWZ.SpectralResidueBlockPhysical

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open SpectralContourCompletion SpectralContourRemoval
open scoped Topology BigOperators

noncomputable def bankLeft (σ a b : ℝ) : ℝ := min (σ*a) (σ*b)
noncomputable def bankRight (σ a b : ℝ) : ℝ := max (σ*a) (σ*b)

/-- The left bank uses l=-b,r=-a, and its actual dk sign is retained. -/
theorem rectangular_period_mirrored (f : ℂ→ℂ) (a b u v : ℝ) :
    rectangularPeriod f (-1) a b u v=rectangleBoundary f (-b) (-a) u v := by
  have hh (y : ℝ) : hEdge f (-1) a b y=hEdge f 1 (-b) (-a) y := by
    unfold hEdge point
    simp only [neg_one_mul,one_mul,Complex.ofReal_neg]
    simpa only [Complex.ofReal_neg] using intervalIntegral.integral_comp_neg
      (f:=fun x : ℝ => f ((x:ℂ)+(y:ℂ)*I)) (a:=a) (b:=b)
  unfold rectangularPeriod rectangleBoundary
  rw [hh,hh]
  simp only [hEdge,vEdge,point,one_mul,neg_one_mul,Complex.ofReal_neg,
    Complex.ofReal_one,neg_mul]
  ring

theorem rectangular_period_standard (f : ℂ→ℂ) {σ : ℝ} (hσ : σ=1 ∨ σ= -1)
    {a b : ℝ} (hab : a ≤ b) (u v : ℝ) :
    rectangularPeriod f σ a b u v=rectangleBoundary f (bankLeft σ a b) (bankRight σ a b) u v := by
  rcases hσ with rfl|rfl
  · simp only [bankLeft,bankRight,one_mul,min_eq_left hab,max_eq_right hab]
    unfold rectangularPeriod rectangleBoundary hEdge vEdge
    simp only [Complex.ofReal_one,one_mul]
    ring
  · simp only [bankLeft,bankRight,neg_one_mul,min_eq_right (neg_le_neg hab),max_eq_left (neg_le_neg hab)]
    exact rectangular_period_mirrored f a b u v

theorem strict_block_standard_region {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} {k : ℂ} {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) (G : StrictPoleBlock Q k σ) :
    strictBlockRegion G=Set.uIcc (bankLeft σ (xFine P Q.n G.left) (xFine P Q.n G.right))
      (bankRight σ (xFine P Q.n G.left) (xFine P Q.n G.right)) ×ℂ
      Set.uIcc (yFine P Q.n G.bottom) (yFine P Q.n G.top) := by
  have hab := ((actual_grid_strict_mono Q).1 G.width_pos).le
  rcases hσ with rfl|rfl
  · simp [strictBlockRegion,cellRect,bankLeft,bankRight,one_mul,min_eq_left hab,max_eq_right hab]
  · simp only [strictBlockRegion,cellRect,bankLeft,bankRight,neg_one_mul,
      min_eq_right (neg_le_neg hab),max_eq_left (neg_le_neg hab)]
    rw [Set.uIcc_comm (-(xFine P Q.n G.left)) (-(xFine P Q.n G.right))]

theorem strict_block_standard_center {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} {k : ℂ} {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) (G : StrictPoleBlock Q k σ) :
    bankLeft σ (xFine P Q.n G.left) (xFine P Q.n G.right) < k.re ∧
      k.re < bankRight σ (xFine P Q.n G.left) (xFine P Q.n G.right) ∧
      yFine P Q.n G.bottom < k.im ∧ k.im < yFine P Q.n G.top := by
  have hab := ((actual_grid_strict_mono Q).1 G.width_pos).le
  have hl := G.real_left
  have hr := G.real_right
  refine ⟨?_,?_,G.imag_bottom,G.imag_top⟩
  · rcases hσ with rfl|rfl
    · simpa [bankLeft,one_mul,min_eq_left hab] using hl
    · simp only [bankLeft,neg_one_mul,min_eq_right (neg_le_neg hab)]
      simp only [neg_one_mul] at hr
      linarith
  · rcases hσ with rfl|rfl
    · simpa [bankRight,one_mul,max_eq_right hab] using hr
    · simp only [bankRight,neg_one_mul,max_eq_left (neg_le_neg hab)]
      simp only [neg_one_mul] at hl
      linarith

/-- Exactly the hypotheses of MAIN's GLOBAL isolated-block theorem,
all derived from actual mesh geometry; no local Taylor radius is asked. -/
theorem actual_standard_block_domain {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} {k : ℂ} {σ : ℝ}
    (hk : k∈P.F) (hσ : σ=1 ∨ σ= -1) (hs : 0 < σ*k.re)
    (G : StrictPoleBlock Q k σ) :
    let S := Set.uIcc (bankLeft σ (xFine P Q.n G.left) (xFine P Q.n G.right))
      (bankRight σ (xFine P Q.n G.left) (xFine P Q.n G.right)) ×ℂ
      Set.uIcc (yFine P Q.n G.bottom) (yFine P Q.n G.top)
    S⊆bankRegion P σ ∧ ∀ z∈S,z∉(bankPoles P σ).erase k := by
  dsimp only
  rw [←strict_block_standard_region hσ G]
  constructor
  · intro z hz
    have hd := actual_strict_block_bank_region hk hσ hs G z hz
    exact ⟨hd.1,hd.2.1,hd.2.2.le⟩
  · intro z hz he
    have hm := Finset.mem_erase.mp he
    have hF := (Finset.mem_filter.mp hm.2).1
    exact hm.1 ((actual_strict_block_single_center hk hσ hs G z hz).mp hF)

end RWZ.SpectralContourRefinement
