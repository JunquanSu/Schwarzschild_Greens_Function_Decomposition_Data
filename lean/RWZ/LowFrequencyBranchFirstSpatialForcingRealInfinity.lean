import RWZ.LowFrequencyBranchFirstSpatialForcingCircle

namespace RWZ.LowFrequencyBranchFirst.SpatialForcing
open Set Filter MeasureTheory
open scoped Topology

noncomputable def firstForcingInfinity (ell : ℕ) (a : ℂ) : ℂ :=
  limUnder atTop (fun x : ℝ => regularForcingPrimitive ell a (x:ℂ))

theorem actual_regular_forcing_real_tail_integrable (ell : ℕ) (hell : 2≤ell) (a : ℂ) :
    ∃ R : ℝ,8<R ∧ IntegrableOn (fun x : ℝ => regularForcing ell a (x:ℂ)) (Ioi R) := by
  obtain ⟨R,C,hR,hC,hbound⟩ := actual_regular_forcing_coordinate_bound ell hell a
  let D := Real.log 3+Real.pi+1
  have hRp : 0<R := by linarith
  have hi := (log_square_tail D hRp).1.const_mul C
  have hc : ContinuousOn (fun x : ℝ => regularForcing ell a (x:ℂ)) (Ioi R) := by
    intro x hx
    have hxR : R<x := hx
    have hxp : 0<x := hRp.trans hxR
    exact ((actual_regular_forcing_analytic ell hell a (x:ℂ) hxp).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  refine ⟨R,hR,hi.mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hxR : R<x := hx
  have hxp : 0<x := hRp.trans hxR
  have hh := hbound (x:ℂ) hxp (by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hxp] using hxR.le)
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hxp] at hh
  rw [Real.log_mul (by norm_num : (3:ℝ)≠0) hxp.ne'] at hh
  convert hh using 1
  dsimp [D]
  ring

/-- Real ordinary tail integrability proves existence of the actual
primitive's infinity limit; the definition is not assigned boundary data. -/
theorem actual_regular_primitive_real_limit (ell : ℕ) (hell : 2≤ell) (a : ℂ) :
    Tendsto (fun x : ℝ => regularForcingPrimitive ell a (x:ℂ)) atTop
      (𝓝 (firstForcingInfinity ell a)) := by
  obtain ⟨R,hR,hi⟩ := actual_regular_forcing_real_tail_integrable ell hell a
  apply tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (a:=R) (f':=fun x : ℝ => regularForcing ell a (x:ℂ))
  · intro x hx
    have hxR : R<x := hx
    have hxp : 0<x := by linarith
    exact (actual_regular_forcing_primitive_derivative ell hell a hxp).comp_ofReal
  · exact hi

end RWZ.LowFrequencyBranchFirst.SpatialForcing
