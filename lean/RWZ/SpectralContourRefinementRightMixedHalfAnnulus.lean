import RWZ.SpectralContourRefinementRightMixedCells

namespace RWZ.SpectralContourRefinement.RightMixed
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

noncomputable def realBank (f : ℂ→ℂ) (σ ε R : ℝ) : ℂ := hEdge f σ ε R 0
noncomputable def originUpperBank (f : ℂ→ℂ) (σ ε : ℝ) : ℂ :=
  hEdge f σ 0 ε ε-((σ:ℂ)*I)*vEdge f σ ε 0 ε
noncomputable def originLowerBank (f : ℂ→ℂ) (σ ε : ℝ) : ℂ :=
  hEdge f σ 0 ε (-ε)+((σ:ℂ)*I)*vEdge f σ ε (-ε) 0
noncomputable def outerUpperBank (f : ℂ→ℂ) (σ R : ℝ) : ℂ :=
  -hEdge f σ 0 R R+((σ:ℂ)*I)*vEdge f σ R 0 R
noncomputable def outerLowerBank (f : ℂ→ℂ) (σ R : ℝ) : ℂ :=
  -hEdge f σ 0 R (-R)-((σ:ℂ)*I)*vEdge f σ R (-R) 0

def UpperHalfL1 (f : ℂ→ℂ) (σ ε R : ℝ) : Prop :=
  IntervalIntegrable (fun x=>f (point σ x 0)) volume ε R ∧
  IntervalIntegrable (fun x=>f (point σ x ε)) volume 0 ε ∧
  IntervalIntegrable (fun y=>f (point σ ε y)) volume 0 ε ∧
  IntervalIntegrable (fun x=>f (point σ x R)) volume 0 R ∧
  IntervalIntegrable (fun y=>f (point σ R y)) volume 0 R ∧
  IntervalIntegrable (fun y=>f (point σ 0 y)) volume ε R

def LowerHalfL1 (f : ℂ→ℂ) (σ ε R : ℝ) : Prop :=
  IntervalIntegrable (fun x=>f (point σ x 0)) volume ε R ∧
  IntervalIntegrable (fun x=>f (point σ x (-ε))) volume 0 ε ∧
  IntervalIntegrable (fun y=>f (point σ ε y)) volume (-ε) 0 ∧
  IntervalIntegrable (fun x=>f (point σ x (-R))) volume 0 R ∧
  IntervalIntegrable (fun y=>f (point σ R y)) volume (-R) 0 ∧
  IntervalIntegrable (fun y=>f (point σ 0 y)) volume (-R) (-ε)

private theorem cell_away_real {σ a b c d : ℝ} (hσ : σ=1 ∨ σ= -1)
    (ha : 0<a) (hab : a≤b) : (0:ℂ)∉cellRect σ a b c d := by
  intro hz
  have hr := hz.1
  rcases hσ with rfl|rfl
  · simp only [one_mul,Complex.zero_re,uIcc_of_le hab] at hr
    change a≤(0:ℝ) ∧ 0≤b at hr
    linarith [hr.1]
  · simp only [neg_one_mul,Complex.zero_re,uIcc_of_ge (neg_le_neg hab)] at hr
    change -b≤(0:ℝ) ∧ 0≤ -a at hr
    linarith [hr.2]

/-- Actual upper reflected nonzero half-annulus: literal physical sides,
all SIX integrals genuine, ONE epsilon, no missing cut segment. -/
theorem actual_upper_half_annulus (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ X Y ε R : ℝ} (hσ : σ=1 ∨ σ= -1) (hX : 0<X) (hY : 0<Y)
    (T : ℝ) (hε : 0<ε) (hεR : ε<R) :
    let f:=upperReflected p ell hell σ T X Y
    UpperHalfL1 f σ ε R ∧
      realBank f σ ε R+originUpperBank f σ ε+outerUpperBank f σ R-
        ((σ:ℂ)*I)*vEdge f σ 0 ε R=0 := by
  dsimp only
  let f:=upperReflected p ell hell σ T X Y
  have hR : 0<R := hε.trans hεR
  have hA := actual_upper_reflected_cell p ell hell hσ hX hY T hε.le hεR.le (by norm_num : (0:ℝ)≤0) hR.le
    (cell_away_real hσ hε hεR.le : (0:ℂ)∉cellRect σ ε R 0 R)
  have hB := actual_upper_reflected_cell p ell hell hσ hX hY T (by norm_num : (0:ℝ)≤0) hε.le hε.le hεR.le
    (show (0:ℂ)∉cellRect σ 0 ε ε R from fun hz=>by have hy:=hz.2;rw [uIcc_of_le hεR.le] at hy;simpa using (not_le.mpr hε) hy.1)
  have hI : IntervalIntegrable (fun y=>f (point σ ε y)) volume 0 ε :=
    hA.2.2.1.mono_set (by rw [uIcc_of_le hε.le,uIcc_of_le hR.le];exact Icc_subset_Icc le_rfl hεR.le)
  have hH : hEdge f σ 0 ε R+hEdge f σ ε R R=hEdge f σ 0 R R :=
    intervalIntegral.integral_add_adjacent_intervals hB.2.1 hA.2.1
  have hV : vEdge f σ ε 0 ε+vEdge f σ ε ε R=vEdge f σ ε 0 R :=
    intervalIntegral.integral_add_adjacent_intervals hI hB.2.2.2.1
  refine ⟨⟨hA.1,hB.1,hI,hB.2.1.trans hA.2.1,hA.2.2.2.1,hB.2.2.1⟩,?_⟩
  dsimp only [realBank,originUpperBank,outerUpperBank]
  linear_combination -hA.2.2.2.2-hB.2.2.2.2+hH-((σ:ℂ)*I)*hV

/-- Actual lower DIRECT half-annulus. Its ordinary axis interval is
[-R,-epsilon], never replaced by the FULL NIA density. -/
theorem actual_lower_half_annulus (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ X Y ε R : ℝ} (hσ : σ=1 ∨ σ= -1) (hX : 0<X) (hY : 0<Y)
    (T : ℝ) (hε : 0<ε) (hεR : ε<R) :
    let f:=RightJost.directFrequencyIntegrand p ell σ T X Y
    LowerHalfL1 f σ ε R ∧
      realBank f σ ε R+originLowerBank f σ ε+outerLowerBank f σ R+
        ((σ:ℂ)*I)*vEdge f σ 0 (-R) (-ε)=0 := by
  dsimp only
  let f:=RightJost.directFrequencyIntegrand p ell σ T X Y
  have hR : 0<R := hε.trans hεR
  have hA := RightJost.actual_direct_closed_bank_cell p ell hell hσ hX hY T hε.le hεR.le (neg_nonpos.mpr hR.le)
    (cell_away_real hσ hε hεR.le : (0:ℂ)∉cellRect σ ε R (-R) 0)
  have hB := RightJost.actual_direct_closed_bank_cell p ell hell hσ hX hY T (by norm_num : (0:ℝ)≤0) hε.le (neg_le_neg hεR.le)
    (show (0:ℂ)∉cellRect σ 0 ε (-R) (-ε) from fun hz=>by have hy:=hz.2;rw [uIcc_of_le (neg_le_neg hεR.le)] at hy;have hh:=hy.2;simp only [Complex.zero_im] at hh;linarith)
  have hI : IntervalIntegrable (fun y=>f (point σ ε y)) volume (-ε) 0 :=
    hA.2.2.1.mono_set (by rw [uIcc_of_le (neg_nonpos.mpr hε.le),uIcc_of_le (neg_nonpos.mpr hR.le)];exact Icc_subset_Icc (neg_le_neg hεR.le) le_rfl)
  have hH : hEdge f σ 0 ε (-R)+hEdge f σ ε R (-R)=hEdge f σ 0 R (-R) :=
    intervalIntegral.integral_add_adjacent_intervals hB.1 hA.1
  have hV : vEdge f σ ε (-R) (-ε)+vEdge f σ ε (-ε) 0=vEdge f σ ε (-R) 0 :=
    intervalIntegral.integral_add_adjacent_intervals hB.2.2.2.1 hI
  refine ⟨⟨hA.2.1,hB.2.1,hI,hB.1.trans hA.1,hA.2.2.2.1,hB.2.2.1⟩,?_⟩
  dsimp only [realBank,originLowerBank,outerLowerBank]
  linear_combination hA.2.2.2.2+hB.2.2.2.2+hH+((σ:ℂ)*I)*hV

end RWZ.SpectralContourRefinement.RightMixed
