import RWZ.LowFrequencyBranchFirstSpatialForcingRealInfinity

namespace RWZ.LowFrequencyBranchFirst.SpatialForcing
open Set Filter
open scoped Topology

/-- The actual regularized first forcing has one common primitive
limit along EVERY RHP path to infinity, not independently assigned
constants for the two physical rays. -/
theorem actual_regular_primitive_path_limit (ell : ℕ) (hell : 2≤ell) (a : ℂ)
    {ι : Type*} {l : Filter ι} {w : ι→ℂ} (hw : ∀ᶠ i in l,0<(w i).re)
    (hn : Tendsto (fun i => ‖w i‖) l atTop) :
    Tendsto (fun i => regularForcingPrimitive ell a (w i)) l
      (𝓝 (firstForcingInfinity ell a)) := by
  obtain ⟨R,C,_hR,_hC,hbound⟩ := actual_regular_primitive_radial_comparison ell hell a
  let D := Real.log 3+Real.pi+1
  have hi : Tendsto (fun i => C*(Real.log (3*‖w i‖)+Real.pi+1)^2/‖w i‖) l (𝓝 0) := by
    have hh := ((log_square_over_radius_limit D).comp hn).const_mul C
    simp only [mul_zero,Function.comp_def] at hh
    apply hh.congr'
    filter_upwards [hn.eventually_gt_atTop (0:ℝ)] with i hi
    rw [Real.log_mul (by norm_num : (3:ℝ)≠0) hi.ne']
    dsimp [D]
    ring
  have hb : ∀ᶠ i in l,
      ‖regularForcingPrimitive ell a (w i)-regularForcingPrimitive ell a (‖w i‖:ℂ)‖≤
        C*(Real.log (3*‖w i‖)+Real.pi+1)^2/‖w i‖ := by
    filter_upwards [hw,hn.eventually_ge_atTop R] with i hi hn
    exact hbound _ hi hn
  have he : Tendsto (fun i => regularForcingPrimitive ell a (w i)-
      regularForcingPrimitive ell a (‖w i‖:ℂ)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall (fun i => norm_nonneg _)) hb hi
  have hr := (actual_regular_primitive_real_limit ell hell a).comp hn
  simpa only [zero_add,Function.comp_def,sub_add_cancel] using he.add hr

theorem actual_regular_primitive_ray_limit (ell : ℕ) (hell : 2≤ell) (a : ℂ)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun u : ℝ => regularForcingPrimitive ell a (exteriorRayPoint A 0 σ u))
      atTop (𝓝 (firstForcingInfinity ell a)) := by
  have hw : ∀ᶠ u : ℝ in atTop,0<(exteriorRayPoint A 0 σ u).re :=
    Eventually.of_forall (fun u => by simpa only [exterior_ray_re,zero_mul,add_zero] using hA)
  have hn : Tendsto (fun u : ℝ => ‖exteriorRayPoint A 0 σ u‖) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    have him : |(exteriorRayPoint A 0 σ u).im|=u := by
      rcases hσ with rfl|rfl <;> simp [exteriorRayPoint,abs_of_nonneg hu]
    simpa only [him,id_eq] using Complex.abs_im_le_norm (exteriorRayPoint A 0 σ u)
  exact actual_regular_primitive_path_limit ell hell a hw hn

end RWZ.LowFrequencyBranchFirst.SpatialForcing
