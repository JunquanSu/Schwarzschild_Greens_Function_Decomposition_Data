import RWZ.SpectralContourRefinementRightMixedFields

namespace RWZ.SpectralContourRefinement.RightMixed
open Set Filter Complex MeasureTheory ExteriorJost ActualFiniteSpectralContour SpectralContourCompletion
open scoped Topology Interval

/-- Derived actual upper reflected closed-cell Cauchy. Upper FULL is
analytic on the nonzero closed UHP; D is analytic inside the physical bank
and continuous on its closed boundary. No cross-cut holomorphy is used. -/
theorem actual_upper_reflected_cell (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ X Y a b c d : ℝ} (hσ : σ=1 ∨ σ= -1) (hX : 0<X) (hY : 0<Y)
    (T : ℝ) (ha : 0≤a) (hab : a≤b) (hc : 0≤c) (hcd : c≤d)
    (h0 : (0:ℂ)∉cellRect σ a b c d) :
    let f:=upperReflected p ell hell σ T X Y
    IntervalIntegrable (fun r=>f (point σ r c)) volume a b ∧
    IntervalIntegrable (fun r=>f (point σ r d)) volume a b ∧
    IntervalIntegrable (fun y=>f (point σ a y)) volume c d ∧
    IntervalIntegrable (fun y=>f (point σ b y)) volume c d ∧
      hEdge f σ a b d-hEdge f σ a b c+
        ((σ:ℂ)*I)*(vEdge f σ a c d-vEdge f σ b c d)=0 := by
  dsimp only
  let K:=cellRect σ a b c d
  let f:=upperReflected p ell hell σ T X Y
  have hKU : ∀ z∈K,0≤z.im ∧ z≠0 := by
    intro z hz
    have hzy := hz.2
    rw [uIcc_of_le hcd] at hzy
    exact ⟨hc.trans hzy.1,fun he=>h0 (he ▸ hz)⟩
  have hF : ContinuousOn (upperIntegrand p ell hell T X Y) K := by
    intro z hz
    exact (actual_upper_boundary_analytic p ell hell T X Y (hKU z hz).1 (hKU z hz).2).continuousAt.continuousWithinAt
  have hD : ContinuousOn (RightJost.directFrequencyIntegrand p ell σ T X Y) K :=
    (RightJost.actual_direct_closed_bank_continuous p ell hell hσ hX hY T).mono
      (RightJost.cellRect_in_nonzero_closed_bank hσ ha hab h0)
  have hcont : ContinuousOn f K := hF.sub hD
  have hdiff : DifferentiableOn ℂ f (Ioo (min (σ*a) (σ*b)) (max (σ*a) (σ*b)) ×ℂ
      Ioo (min c d) (max c d)) := by
    intro z hz
    have hzK : z∈K := by
      change z.re∈uIcc (σ*a) (σ*b) ∧ z.im∈uIcc c d
      exact ⟨⟨hz.1.1.le,hz.1.2.le⟩,⟨hz.2.1.le,hz.2.2.le⟩⟩
    have hb := RightJost.open_cell_in_strict_bank hσ ha hab hz
    exact ((actual_upper_boundary_analytic p ell hell T X Y (hKU z hzK).1 (hKU z hzK).2).sub
      ((RightJost.actual_direct_bank_analytic p ell hell hσ hX hY T) z hb)).differentiableAt.differentiableWithinAt
  have hh (y : ℝ) (hy : y∈Icc c d) :
      IntervalIntegrable (fun r=>f (point σ r y)) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    apply hcont.comp (by unfold point;fun_prop)
    intro r hr
    exact point_mem_cell hσ hab hcd hr hy
  have hv (r : ℝ) (hr : r∈Icc a b) :
      IntervalIntegrable (fun y=>f (point σ r y)) volume c d := by
    apply ContinuousOn.intervalIntegrable_of_Icc hcd
    apply hcont.comp (by unfold point;fun_prop)
    intro y hy
    exact point_mem_cell hσ hab hcd hr hy
  exact ⟨hh c ⟨le_rfl,hcd⟩,hh d ⟨hcd,le_rfl⟩,
    hv a ⟨le_rfl,hab⟩,hv b ⟨hab,le_rfl⟩,
    RightJost.cauchy_closed_physical_cell hσ f a b c d hcont hdiff⟩

end RWZ.SpectralContourRefinement.RightMixed
