import RWZ.ActualFiniteSpectralContourMesh

namespace RWZ.ActualFiniteSpectralContour
open Set Filter Metric Complex MeasureTheory
open scoped Topology Interval

noncomputable def point (σ r y : ℝ) : ℂ := ((σ*r:ℝ):ℂ)+(y:ℂ)*I
noncomputable def hEdge (f : ℂ→ℂ) (σ a b y : ℝ) : ℂ :=
  ∫ r in a..b, f (point σ r y)
noncomputable def vEdge (f : ℂ→ℂ) (σ r c d : ℝ) : ℂ :=
  ∫ y in c..d, f (point σ r y)
def cellRect (σ a b c d : ℝ) : Set ℂ := uIcc (σ*a) (σ*b) ×ℂ uIcc c d

theorem point_components (σ r y : ℝ) : (point σ r y).re=σ*r ∧ (point σ r y).im=y := by
  simp [point]

theorem point_horizontal_derivative (σ y r : ℝ) :
    HasDerivAt (fun t => point σ t y) (σ:ℂ) r := by
  have h := (Complex.ofRealCLM.hasDerivAt (x:=r)).const_mul (σ:ℂ)
  convert h.add_const ((y:ℂ)*I) using 1 <;> simp [point,Complex.ofRealCLM_apply]

theorem point_vertical_derivative (σ r y : ℝ) :
    HasDerivAt (fun t => point σ r t) I y := by
  have h := (Complex.ofRealCLM.hasDerivAt (x:=y)).mul_const I
  convert h.const_add (((σ*r:ℝ):ℂ)) using 1
  simp [point,Complex.ofRealCLM_apply]

theorem point_mem_cell {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {a b c d r y : ℝ}
    (hab : a≤b) (hcd : c≤d) (hr : r∈Icc a b) (hy : y∈Icc c d) :
    point σ r y∈cellRect σ a b c d := by
  rw [cellRect]
  change (point σ r y).re∈uIcc (σ*a) (σ*b) ∧ (point σ r y).im∈uIcc c d
  rw [(point_components σ r y).1,(point_components σ r y).2,uIcc_of_le hcd]
  refine ⟨?_,hy⟩
  rcases hσ with rfl|rfl
  · simpa only [one_mul,uIcc_of_le hab] using hr
  · simp only [neg_one_mul,uIcc_of_ge (neg_le_neg hab)]
    exact ⟨neg_le_neg hr.2,neg_le_neg hr.1⟩

/-- Literal four physical k-plane edges, with mirrored-bank orientation
derived from the negative real coordinate substitution. -/
theorem analytic_physical_cell {σ : ℝ} (hσ : σ=1 ∨ σ= -1)
    (f : ℂ→ℂ) (a b c d : ℝ) (ha : AnalyticOnNhd ℂ f (cellRect σ a b c d)) :
    hEdge f σ a b d-hEdge f σ a b c+
      ((σ:ℂ)*I)*(vEdge f σ a c d-vEdge f σ b c d)=0 := by
  have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    (point σ a c) (point σ b d) (by
      simpa [cellRect,point,Complex.mul_re,Complex.mul_im] using ha.differentiableOn)
  simp only [(point_components σ a c).1,(point_components σ a c).2,
    (point_components σ b d).1,(point_components σ b d).2,smul_eq_mul] at hc
  rcases hσ with rfl|rfl
  · simp only [hEdge,vEdge,point,one_mul,Complex.ofReal_one] at hc ⊢
    linear_combination -hc
  · have hn (y : ℝ) : hEdge f (-1) a b y =
        -(∫ x in -a..-b, f ((x:ℂ)+(y:ℂ)*I)) := by
      unfold hEdge point
      simp only [neg_one_mul,Complex.ofReal_neg]
      have h := intervalIntegral.integral_comp_neg
        (f:=fun x : ℝ => f ((x:ℂ)+(y:ℂ)*I)) (a:=a) (b:=b)
      calc
        _ = ∫ x in -b..-a, f ((x:ℂ)+(y:ℂ)*I) := by
          simpa only [Complex.ofReal_neg] using h
        _ = _ := intervalIntegral.integral_symm (-a) (-b)
    rw [hn d,hn c]
    simp only [vEdge,point,neg_one_mul,Complex.ofReal_neg,Complex.ofReal_neg,
      Complex.ofReal_one,neg_mul,one_mul] at hc ⊢
    linear_combination hc

/-- Every retained physical edge is genuinely interval integrable. -/
theorem analytic_physical_edges {σ : ℝ} (hσ : σ=1 ∨ σ= -1)
    (f : ℂ→ℂ) {a b c d : ℝ} (hab : a≤b) (hcd : c≤d)
    (ha : AnalyticOnNhd ℂ f (cellRect σ a b c d)) :
    IntervalIntegrable (fun r => f (point σ r c)) volume a b ∧
    IntervalIntegrable (fun r => f (point σ r d)) volume a b ∧
    IntervalIntegrable (fun y => f (point σ a y)) volume c d ∧
    IntervalIntegrable (fun y => f (point σ b y)) volume c d := by
  have hh (y : ℝ) (hy : y∈Icc c d) :
      IntervalIntegrable (fun r => f (point σ r y)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    intro r hr
    have hP : ContinuousAt (fun t : ℝ => point σ t y) r := by unfold point; fun_prop
    exact ((ha _ (point_mem_cell hσ hab hcd hr hy)).continuousAt.comp
      (f:=fun t : ℝ => point σ t y) hP).continuousWithinAt
  have hv (r : ℝ) (hr : r∈Icc a b) :
      IntervalIntegrable (fun y => f (point σ r y)) volume c d := by
    apply ContinuousOn.intervalIntegrable_of_Icc hcd
    intro y hy
    exact ((ha _ (point_mem_cell hσ hab hcd hr hy)).continuousAt.comp
      (by unfold point; fun_prop : ContinuousAt (fun y => point σ r y) y)).continuousWithinAt
  exact ⟨hh c ⟨le_rfl,hcd⟩,hh d ⟨hcd,le_rfl⟩,hv a ⟨le_rfl,hab⟩,hv b ⟨hab,le_rfl⟩⟩

end RWZ.ActualFiniteSpectralContour
