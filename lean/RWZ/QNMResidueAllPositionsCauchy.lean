import RWZ.QNMResidueAllPositionsRoots

namespace RWZ.QNMResidueAllPositions
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology

theorem target_analytic (s : ℂ) (X : ℝ) : AnalyticAt ℂ (fun z=>target z X) s := by
  have hm : AnalyticAt ℂ PhysicalIncidenceN1.mu s := by
    unfold PhysicalIncidenceN1.mu horizonFloquetMultiplier
    fun_prop
  have hd : AnalyticAt ℂ leftMode s := by
    have hc : AnalyticAt ℂ (fun _ : ℂ=>2*Complex.I) s := analyticAt_const
    have he := (hm.sub (hm.inv (PhysicalIncidenceN1.mu_nonzero s))).div hc
      (mul_ne_zero (by norm_num : (2:ℂ)≠0) Complex.I_ne_zero)
    convert he using 1
    funext z
    exact left_mode_dictionary z
  by_cases hx : 0<X
  · simpa only [target,if_pos hx] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ=>((1,-1):RadialState)) s)
  · simpa only [target,if_neg hx] using hd.prod hd

/-- Actual frequency derivative of the two-row error, by the unit-radius
Cauchy contour lying in the SAME whole fixed frequency disk. This is NOT
a derivative assigned to a pointwise O remainder. -/
theorem actual_mode_cauchy_ready (ell : ℕ) (hell : 2≤ell) {X : ℝ} (hX : X≠0) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧ ∀n : ℕ,N0≤n →
      ∀z∈closedBall (PhysicalQNM.center n) radius,
        ‖deriv (fun s=>mode ell hell (realCenter n) s X-target s X) z‖≤C/sqrt (realCenter n) := by
  obtain ⟨Rm,Cm,_hRm,hCm,hm⟩ := actual_mode_disk_ready ell hell width_pos hX
  obtain ⟨N0,hcut⟩ := index_cutoff ell Rm 1
  refine ⟨N0,Cm,hCm,?_⟩
  intro n hn z hz
  have hR := (hcut n hn).1
  obtain ⟨ha,hb⟩ := hm (realCenter n) hR
  have he : AnalyticOnNhd ℂ (fun s=>mode ell hell (realCenter n) s X-target s X)
      (closedBall (-(realCenter n:ℂ)) (height+2)) := fun s hs=>(ha s hs).sub (target_analytic s X)
  have hsub := root_unit_disk_contained n hz
  have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1)
    (he.differentiableOn.diffContOnCl_ball hsub) (fun w hw=>
      (hb w (show ‖w+(realCenter n:ℂ)‖≤height+2 by
        simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hsub (sphere_subset_closedBall hw))).2)
  simpa only [div_one] using hh

end RWZ.QNMResidueAllPositions
