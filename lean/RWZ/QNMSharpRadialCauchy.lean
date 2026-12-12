import RWZ.QNMSharpRadialPositive

namespace RWZ.QNMSharpRadial
open Real Complex Set Filter Metric MeasureTheory GreenKernel
open scoped Topology

theorem unit_disk_contained {a R : ℝ} {z : ℂ} (hz : ‖z+(R:ℂ)‖≤a) :
    closedBall z 1⊆closedBall (-(R:ℂ)) (a+1) := by
  intro w hw
  have hwz : ‖w-z‖≤1 := by simpa only [mem_closedBall,dist_eq_norm] using hw
  rw [mem_closedBall,dist_eq_norm,sub_neg_eq_add]
  have he : w+(R:ℂ)=(w-z)+(z+(R:ℂ)) := by ring
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add hwz hz).trans_eq (by ring))

/-- Frequency derivative of the entire analytic Hhat error from Cauchy
on a proved whole disk. R and X are FIXED during differentiation. -/
theorem actual_negative_cauchy_ready (ell : ℕ) (hell : 2≤ell)
    {a X : ℝ} (ha : 0<a) (hX : X<0) :
    ∃R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀R : ℝ,R0≤R →∀z : ℂ,‖z+(R:ℂ)‖≤a →
      ‖deriv (fun s=>QNMActualHorizon.negativeWeighted ell hell R s X-
        (PhysicalIncidenceProjector.factor s,PhysicalIncidenceProjector.factor s)) z‖≤C/R := by
  have ha1 : 0<a+1 := by linarith
  obtain ⟨Rs,C,hRs,hC,hb⟩ := actual_negative_error_sharp ell hell ha1 hX
  refine ⟨max Rs (PhysicalIncidenceProjector.threshold .axial ell (a+1)),C,
    lt_of_lt_of_le hRs (le_max_left _ _),hC,?_⟩
  intro R hR z hz
  have hsub := unit_disk_contained hz
  have he : AnalyticOnNhd ℂ (fun s=>QNMActualHorizon.negativeWeighted ell hell R s X-
      (PhysicalIncidenceProjector.factor s,PhysicalIncidenceProjector.factor s)) (closedBall (-(R:ℂ)) (a+1)) := by
    intro s hs
    have ht : AnalyticAt ℂ (fun s=>PhysicalIncidenceProjector.factor s) s := by
      unfold PhysicalIncidenceProjector.factor; fun_prop
    exact (QNMActualHorizon.actual_negative_analytic ell hell ha1 ((le_max_right _ _).trans hR) X s hs).sub (ht.prod ht)
  have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1)
    (he.differentiableOn.diffContOnCl_ball hsub) (fun w hw=>by
      have hws : ‖w+(R:ℂ)‖≤a+1 := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hsub (sphere_subset_closedBall hw)
      simpa only [QNMActualHorizon.target_factor] using hb R ((le_max_left _ _).trans hR) w hws)
  simpa only [div_one] using hd

/-- SAME analytic UP family on the larger disk a+1; only its genuine
bank overlap represents the original physical bank. Both spatial rows
and their frequency-error derivative are controlled without a desired
normalization premise or differentiation of pointwise O. -/
theorem actual_positive_cauchy_ready (ell : ℕ) (hell : 2≤ell)
    {a X : ℝ} (ha : 0<a) (hX : 0<X) :
    ∃R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀R : ℝ,R0≤R →∀z : ℂ,‖z+(R:ℂ)‖≤a →
      ‖deriv (fun s=>QNMActualRadial.fixedWeightedState ell (a+1) R s X-((1,-1):RadialState)) z‖≤C/R := by
  have ha1 : 0<a+1 := by linarith
  have hB : ExteriorCollar.farHeight<QNMActualRadial.fixedHeight := by
    unfold QNMActualRadial.fixedHeight; exact lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  obtain ⟨Rs,C,hRs,hC,hb⟩ := actual_positive_error_sharp ell hell ha1 hB hX
  refine ⟨max Rs (8*((a+1)+1)),C,lt_of_lt_of_le hRs (le_max_left _ _),hC,?_⟩
  intro R hR z hz
  have hsub := unit_disk_contained hz
  have he : AnalyticOnNhd ℂ (fun s=>QNMActualRadial.fixedWeightedState ell (a+1) R s X-((1,-1):RadialState))
      (closedBall (-(R:ℂ)) (a+1)) := by
    intro s hs
    exact (QNMActualRadial.actual_weighted_analytic ell hell ha1 ((le_max_right _ _).trans hR) hB X s hs).sub analyticAt_const
  have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1)
    (he.differentiableOn.diffContOnCl_ball hsub) (fun w hw=>by
      have hws : ‖w+(R:ℂ)‖≤a+1 := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hsub (sphere_subset_closedBall hw)
      exact hb R ((le_max_left _ _).trans hR) w hws)
  simpa only [div_one] using hd

end RWZ.QNMSharpRadial
