import RWZ.SpecialFrequencyRemovable
import RWZ.SpecialFrequencyMiracleControl

namespace RWZ
open Filter
open scoped Topology

theorem removable_control_ell_two (X : ℝ) :
    removableASIndex 2 = 8 ∧
    AnalyticAt ℂ (physicalRWLowerASGerm 6 8 X) (-4) := by
  refine ⟨removable_ell_two_index, ?_⟩
  convert removable_integer_ell_germ_analytic 2 (by norm_num) X using 1 <;>
    norm_num [removableASIndex, multipoleL]

/-- A deliberately corrupted assigned point. Its punctured germ is constant
one, and hence its unique analytic continuation is one, although f(0)=7. -/
noncomputable def removableWrongPointModel (s : ℂ) : ℂ := if s = 0 then 7 else 1

theorem removable_control_wrong_point_meromorphic :
    MeromorphicAt removableWrongPointModel 0 := by
  apply (show AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) 0 from analyticAt_const).meromorphicAt.congr
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp [removableWrongPointModel, show s ≠ 0 from hs]

theorem removable_control_wrong_point_regularized :
    (fun s : ℂ => (s-0)*removableWrongPointModel s) = id := by
  funext s
  by_cases hs : s = 0 <;> simp [removableWrongPointModel, hs]

theorem removable_control_wrong_point_zero_residue :
    Tendsto (fun s : ℂ => (s-0)*removableWrongPointModel s) (𝓝[≠] 0) (𝓝 0) := by
  rw [removable_control_wrong_point_regularized]
  exact tendsto_id.mono_left nhdsWithin_le_nhds

theorem removable_control_finite_extension_not_assigned :
    removableGerm removableWrongPointModel 0 0 = 1 ∧ removableWrongPointModel 0 = 7 := by
  constructor
  · rw [removable_germ_finite_value, removable_control_wrong_point_regularized]
    exact deriv_id _
  · norm_num [removableWrongPointModel]

theorem removable_control_wrong_point_extension_analytic :
    AnalyticAt ℂ (removableGerm removableWrongPointModel 0) 0 :=
  removable_germ_analytic removable_control_wrong_point_meromorphic
    removable_control_wrong_point_zero_residue

/-- Retain the previous independent FREE recurrence selection countermodel. -/
theorem removable_control_free_resonant_selection :
    physicalFrobeniusResidue (fun _ => 0) 8 = 0 ∧ miracleFreeSeedCoeff 8 = 1 :=
  miracle_free_zero_obstruction_nonzero_resonant_seed

end RWZ
