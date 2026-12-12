import RWZ.SpectralContourCompletionRestoreGeometry

namespace RWZ.SpectralContourCompletion
open Set Filter Metric Complex MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

/-- The literal CCW three-edge shell of the restored local slit box.
Each mirrored horizontal edge uses Gauss's already proved physical
orientation dictionary; no omitted dk or source factor is inserted. -/
noncomputable def restoredLoop (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (ν h T X Y : ℝ) : ℂ :=
  -(hEdge (integrand p ell hell 1 T X Y) 1 0 h (-ν+h)-
    hEdge (integrand p ell hell 1 T X Y) 1 0 h (-ν-h)-
    I*vEdge (integrand p ell hell 1 T X Y) 1 h (-ν-h) (-ν+h)+
    hEdge (integrand p ell hell (-1) T X Y) (-1) 0 h (-ν+h)-
    hEdge (integrand p ell hell (-1) T X Y) (-1) 0 h (-ν-h)+
    I*vEdge (integrand p ell hell (-1) T X Y) (-1) h (-ν-h) (-ν+h))

theorem safe_restored_cut_integrable (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ ν h : ℝ} (hσ : σ=1 ∨ σ= -1) (hh : 0<h) (hν : 0<ν-h) (T X Y : ℝ)
    (ha : AnalyticOnNhd ℂ (integrand p ell hell σ T X Y) (cellRect σ 0 h (-ν-h) (-ν+h))) :
    IntervalIntegrable (cutValue p ell hell σ T X Y) volume (ν-h) (ν+h) := by
  have hi := (analytic_physical_edges hσ (integrand p ell hell σ T X Y) hh.le (by linarith : -ν-h≤ -ν+h) ha).2.2.1
  have hn := (IntervalIntegrable.iff_comp_neg.mp hi).symm
  have hn' : IntervalIntegrable (fun v => integrand p ell hell σ T X Y (point σ 0 (-v))) volume (ν-h) (ν+h) := by
    convert hn using 1 <;> ring
  apply hn'.congr
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
  have hv' := uIoc_subset_uIcc hv
  rw [uIcc_of_le (by linarith : ν-h≤ν+h)] at hv'
  have hp : 0<v := hν.trans_le hv'.1
  have he : point σ 0 (-v)= -I*(v:ℂ) := by simp [point];ring
  rw [he]
  exact actual_integrand_cut p ell hell hσ T X Y hp

/-- Actual two-bank local restoration. The finite CCW exclusion shell
is replaced by the true cut interval, with +i in Gauss's boundary equation.
The only intermediate analytic input is discharged by the final actual
automatic-plan consumer below. -/
theorem safe_restoration_identity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {ν h : ℝ} (hh : 0<h) (hν : 0<ν-h) (T X Y : ℝ)
    (ha : ∀ σ : ℝ,(σ=1 ∨ σ= -1) →
      AnalyticOnNhd ℂ (integrand p ell hell σ T X Y) (cellRect σ 0 h (-ν-h) (-ν+h))) :
    IntervalIntegrable (cutJump p ell hell T X Y) volume (ν-h) (ν+h) ∧
      restoredLoop p ell hell ν h T X Y=
        I*(∫ v in (ν-h)..(ν+h),cutJump p ell hell T X Y v) := by
  have hip := safe_restored_cut_integrable p ell hell (Or.inl rfl) hh hν T X Y (ha 1 (Or.inl rfl))
  have him := safe_restored_cut_integrable p ell hell (Or.inr rfl) hh hν T X Y (ha (-1) (Or.inr rfl))
  have hj : IntervalIntegrable (cutJump p ell hell T X Y) volume (ν-h) (ν+h) := by
    have he : cutJump p ell hell T X Y=fun v => cutValue p ell hell 1 T X Y v-cutValue p ell hell (-1) T X Y v := by
      funext v
      unfold cutJump cutValue
      ring
    rw [he]
    exact hip.sub him
  have hc : vEdge (integrand p ell hell 1 T X Y) 1 0 (-ν-h) (-ν+h)-
      vEdge (integrand p ell hell (-1) T X Y) (-1) 0 (-ν-h) (-ν+h)=
        ∫ v in (ν-h)..(ν+h),cutJump p ell hell T X Y v := by
    rw [negative_axis_edge p ell hell (Or.inl rfl) T X Y (by linarith : -ν-h≤ -ν+h) (by linarith : -ν+h<0),
      negative_axis_edge p ell hell (Or.inr rfl) T X Y (by linarith : -ν-h≤ -ν+h) (by linarith : -ν+h<0),
      show -(-ν+h)=ν-h by ring,show -(-ν-h)=ν+h by ring,
      ←intervalIntegral.integral_sub hip him]
    apply intervalIntegral.integral_congr
    intro v _
    unfold cutJump cutValue
    ring
  have hp := analytic_physical_cell (Or.inl rfl) (integrand p ell hell 1 T X Y) 0 h (-ν-h) (-ν+h) (ha 1 (Or.inl rfl))
  have hm := analytic_physical_cell (Or.inr rfl) (integrand p ell hell (-1) T X Y) 0 h (-ν-h) (-ν+h) (ha (-1) (Or.inr rfl))
  simp only [Complex.ofReal_one,Complex.ofReal_neg,one_mul,neg_mul] at hp hm
  refine ⟨hj,?_⟩
  unfold restoredLoop
  linear_combination -hp-hm+I*hc

/-- Physical automatic-plan restoration consumer. All local geometry,
source-W regularity, analytic cells and genuine cut integrability are
derived. Unknown middle poles remain excluded by the EXACT finite set.
This is a finite full-Green patch identity, not mixed/origin completion. -/
theorem actual_regular_cut_restoration (ell : ℕ) (hell : 2≤ell) (c : ℝ) (hc : 0<c) (M : ℝ) :
    ∃ P : ContourPlan ell hell c,M<P.R ∧ ∀ (p : Parity) (T X Y ν : ℝ),
      P.ε<ν → ν<P.R → -I*(ν:ℂ)∉P.F →
      ∃ h : ℝ,0<h ∧ P.ε<ν-h ∧ ν+h<P.R ∧
        IntervalIntegrable (cutJump p ell hell T X Y) volume (ν-h) (ν+h) ∧
        restoredLoop p ell hell ν h T X Y=I*(∫ v in (ν-h)..(ν+h),cutJump p ell hell T X Y v) := by
  obtain ⟨P,hP⟩ := actual_contour_plan_exists ell hell c hc M
  refine ⟨P,hP,fun p T X Y ν hεν hνR hF => ?_⟩
  obtain ⟨h,hh,he,hR,ha⟩ := actual_cut_restoration_geometry ell hell P p T X Y hεν hνR hF
  have hj := safe_restoration_identity p ell hell hh (P.ε_pos.trans he) T X Y ha
  exact ⟨h,hh,he,hR,hj⟩

end RWZ.SpectralContourCompletion
