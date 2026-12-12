import RWZ.RightDirectContourRegularity
import RWZ.ActualFiniteSpectralContourCells

namespace RWZ.RightJost
open Set Filter Complex ExteriorJost MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

/-- A reflected-coordinate rectangle stays in the corresponding closed
bank. The geometric origin exclusion is required, not automatic. -/
theorem cellRect_in_nonzero_closed_bank {σ a b c d : ℝ}
    (hσ : σ=1 ∨ σ= -1) (ha : 0≤a) (hab : a≤b)
    (h0 : (0:ℂ)∉cellRect σ a b c d) :
    cellRect σ a b c d⊆{k : ℂ|0≤σ*k.re ∧ k≠0} := by
  intro k hk
  refine ⟨?_,fun he=>h0 (he ▸ hk)⟩
  have hr := hk.1
  rcases hσ with rfl|rfl
  · simp only [one_mul,uIcc_of_le hab] at hr ⊢
    exact ha.trans hr.1
  · have hneg : -b≤ -a := neg_le_neg hab
    simp only [neg_one_mul,uIcc_of_ge hneg] at hr ⊢
    change -b≤k.re ∧ k.re≤ -a at hr
    linarith [hr.2]

theorem open_cell_in_strict_bank {σ a b c d : ℝ}
    (hσ : σ=1 ∨ σ= -1) (ha : 0≤a) (hab : a≤b) :
    (Ioo (min (σ*a) (σ*b)) (max (σ*a) (σ*b)) ×ℂ
      Ioo (min c d) (max c d))⊆{k : ℂ|0<σ*k.re} := by
  intro k hk
  have hr := hk.1
  rcases hσ with rfl|rfl
  · simp only [one_mul,min_eq_left hab,max_eq_right hab] at hr ⊢
    exact ha.trans_lt hr.1
  · have hneg : -b≤ -a := neg_le_neg hab
    simp only [neg_one_mul,min_eq_right hneg,max_eq_left hneg] at hr ⊢
    change -b<k.re ∧ k.re< -a at hr
    change 0< -k.re
    linarith [hr.2]

/-- Cauchy-Goursat with one or more sides on the bank boundary. Only the
OPEN rectangle is required to be holomorphic; the closed boundary is
required to be continuous. No cross-cut analytic continuation is assumed. -/
theorem cauchy_closed_physical_cell {σ : ℝ} (hσ : σ=1 ∨ σ= -1)
    (f : ℂ→ℂ) (a b c d : ℝ) (hc : ContinuousOn f (cellRect σ a b c d))
    (hd : DifferentiableOn ℂ f (Ioo (min (σ*a) (σ*b)) (max (σ*a) (σ*b)) ×ℂ
      Ioo (min c d) (max c d))) :
    hEdge f σ a b d-hEdge f σ a b c+
      ((σ:ℂ)*I)*(vEdge f σ a c d-vEdge f σ b c d)=0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f
    (point σ a c) (point σ b d) (by
      simpa [cellRect,point,Complex.mul_re,Complex.mul_im] using hc) (by
      simpa [point,Complex.mul_re,Complex.mul_im] using hd)
  simp only [(point_components σ a c).1,(point_components σ a c).2,
    (point_components σ b d).1,(point_components σ b d).2,smul_eq_mul] at h
  rcases hσ with rfl|rfl
  · simp only [hEdge,vEdge,point,one_mul,Complex.ofReal_one] at h ⊢
    linear_combination -h
  · have hn (y : ℝ) : hEdge f (-1) a b y =
        -(∫x in -a..-b,f ((x:ℂ)+(y:ℂ)*I)) := by
      unfold hEdge point
      simp only [neg_one_mul,Complex.ofReal_neg]
      have hn' := intervalIntegral.integral_comp_neg
        (f:=fun x : ℝ=>f ((x:ℂ)+(y:ℂ)*I)) (a:=a) (b:=b)
      calc
        _=∫x in -b..-a,f ((x:ℂ)+(y:ℂ)*I) := by
          simpa only [Complex.ofReal_neg] using hn'
        _=_ := intervalIntegral.integral_symm (-a) (-b)
    rw [hn d,hn c]
    simp only [vEdge,point,neg_one_mul,Complex.ofReal_neg,
      Complex.ofReal_one,neg_mul,one_mul] at h ⊢
    linear_combination h

/-- The actual direct kernel has zero period on every nonzero bank
rectangle, including rectangles TOUCHING the PIA/NIA bank boundary. -/
theorem actual_direct_closed_bank_cell (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ X Y a b c d : ℝ} (hσ : σ=1 ∨ σ= -1) (hX : 0<X) (hY : 0<Y)
    (T : ℝ) (ha : 0≤a) (hab : a≤b) (hcd : c≤d)
    (h0 : (0:ℂ)∉cellRect σ a b c d) :
    let f:=directFrequencyIntegrand p ell σ T X Y
    IntervalIntegrable (fun r=>f (point σ r c)) volume a b ∧
    IntervalIntegrable (fun r=>f (point σ r d)) volume a b ∧
    IntervalIntegrable (fun y=>f (point σ a y)) volume c d ∧
    IntervalIntegrable (fun y=>f (point σ b y)) volume c d ∧
      hEdge f σ a b d-hEdge f σ a b c+
        ((σ:ℂ)*I)*(vEdge f σ a c d-vEdge f σ b c d)=0 := by
  dsimp only
  let f:=directFrequencyIntegrand p ell σ T X Y
  have hc : ContinuousOn f (cellRect σ a b c d) :=
    (actual_direct_closed_bank_continuous p ell hell hσ hX hY T).mono
      (cellRect_in_nonzero_closed_bank hσ ha hab h0)
  have hd : DifferentiableOn ℂ f (Ioo (min (σ*a) (σ*b)) (max (σ*a) (σ*b)) ×ℂ
      Ioo (min c d) (max c d)) :=
    ((actual_direct_bank_analytic p ell hell hσ hX hY T).mono
      (open_cell_in_strict_bank hσ ha hab)).differentiableOn
  have hh (y : ℝ) (hy : y∈Icc c d) :
      IntervalIntegrable (fun r=>f (point σ r y)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    apply hc.comp (by unfold point;fun_prop)
    intro r hr
    exact point_mem_cell hσ hab hcd hr hy
  have hv (r : ℝ) (hr : r∈Icc a b) :
      IntervalIntegrable (fun y=>f (point σ r y)) volume c d := by
    apply ContinuousOn.intervalIntegrable_of_Icc hcd
    apply hc.comp (by unfold point;fun_prop)
    intro y hy
    exact point_mem_cell hσ hab hcd hr hy
  exact ⟨hh c ⟨le_rfl,hcd⟩,hh d ⟨hcd,le_rfl⟩,
    hv a ⟨le_rfl,hab⟩,hv b ⟨hab,le_rfl⟩,
    cauchy_closed_physical_cell hσ f a b c d hc hd⟩

end RWZ.RightJost
