import RWZ.SpectralResidueBlockPhysical
import RWZ.SpectralContourRefinementRegion

namespace RWZ.SpectralOrdinaryNamed
open Set Complex MeasureTheory ActualFiniteSpectralContour SpectralContourRefinement SpectralContourCompletion SpectralContourRemoval
open scoped Interval

theorem negative_horizontal_general (f : ℂ→ℂ) (a b y : ℝ) :
    hEdge f (-1) a b y=hEdge f 1 (-b) (-a) y := by
  unfold hEdge
  have he : (fun r : ℝ=>f (point (-1) r y))=(fun r : ℝ=>f (point 1 (-r) y)) := by
    funext r
    apply congrArg f
    simp [point]
  rw [he]
  exact intervalIntegral.integral_comp_neg (f:=fun x : ℝ=>f (point 1 x y))

theorem negative_period_rectangle (f : ℂ→ℂ) (a b u v : ℝ) :
    rectangularPeriod f (-1) a b u v=rectangleBoundary f (-b) (-a) u v := by
  unfold rectangularPeriod
  rw [negative_horizontal_general,negative_horizontal_general]
  unfold rectangleBoundary hEdge vEdge
  simp only [point,neg_one_mul,one_mul,Complex.ofReal_neg,Complex.ofReal_one,neg_mul]
  ring

theorem positive_period_rectangle (f : ℂ→ℂ) (a b u v : ℝ) :
    rectangularPeriod f 1 a b u v=rectangleBoundary f a b u v := by
  unfold rectangularPeriod rectangleBoundary hEdge vEdge
  simp only [Complex.ofReal_one,one_mul]
  ring

theorem actual_region_subset {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} {a : ℂ} {σ : ℝ}
    (ha : a∈P.F) (hσ : σ=1 ∨ σ= -1) (hs : 0<σ*a.re) (G : StrictPoleBlock Q a σ) :
    strictBlockRegion G⊆bankRegion P σ := by
  intro z hz
  have h := actual_strict_block_bank_region ha hσ hs G z hz
  exact ⟨h.1,h.2.1,h.2.2.le⟩

theorem actual_no_other_centers {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} {a : ℂ} {σ : ℝ}
    (ha : a∈P.F) (hσ : σ=1 ∨ σ= -1) (hs : 0<σ*a.re) (G : StrictPoleBlock Q a σ) :
    ∀z∈strictBlockRegion G,z∉(bankPoles P σ).erase a := by
  classical
  intro z hz hmem
  have hm := Finset.mem_erase.mp hmem
  have hF := (Finset.mem_filter.mp hm.2).1
  exact hm.1 ((actual_strict_block_single_center ha hσ hs G z hz).mp hF)

end RWZ.SpectralOrdinaryNamed
