import RWZ.QNMParityTransferLeading

namespace RWZ.QNMParityTransfer
open Real Complex Set Filter Metric ExteriorJost PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology

/-- Analyticity of the ACTUAL Darboux-transformed hatted state family,
not an assertion that it is outgoing at nonzero-incidence parameters. -/
theorem zmode_analytic (ell : ℕ) (hell : 2≤ell) (R X : ℝ) {s : ℂ}
    (hh : AnalyticAt ℂ (fun t=>QNMResidueAllPositions.mode ell hell R t X) s)
    (hs0 : s≠0) (hg : gamma ell-s≠0) :
    AnalyticAt ℂ (fun t=>zMode ell hell R t X) s := by
  have h1 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (QNMResidueAllPositions.mode ell hell R s X)).comp_of_eq hh rfl
  have h2 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (QNMResidueAllPositions.mode ell hell R s X)).comp_of_eq hh rfl
  have hden : AnalyticAt ℂ (fun t : ℂ=>gamma ell-t) s := analyticAt_const.sub analyticAt_id
  have hu : AnalyticAt ℂ (fun _ : ℂ=>U ell X) s := analyticAt_const
  have hc : AnalyticAt ℂ (fun _ : ℂ=>U ell X^2-gamma ell^2) s := analyticAt_const
  exact (((analyticAt_id.mul h2).add (hu.mul h1)).div hden hg).prod
    ((((analyticAt_id.add (hc.div analyticAt_id hs0)).mul h1).add (hu.mul h2)).div hden hg)

/-- Cauchy differentiates the WHOLE analytic sharp parity error, not a
pointwise O bound. Every unit circle about the root disk is controlled. -/
theorem actual_state_parity_cauchy_ready (ell : ℕ) (hell : 2≤ell) {X : ℝ} (hX : X≠0) :
    ∃N0 : ℕ,∃C : ℝ,0<C ∧ ∀n : ℕ,N0≤n →∀z∈closedBall (PhysicalQNM.center n) radius,
      ‖deriv (fun s=>zMode ell hell (realCenter n) s X-
        spatialSign X • QNMResidueAllPositions.mode ell hell (realCenter n) s X) z‖≤C/realCenter n := by
  obtain ⟨Rs,CS,M,_hRs,hCS,_hM,hS⟩ := actual_state_disk_ready ell hell width_pos hX
  obtain ⟨Ra,CA,_hRa,_hCA,hA⟩ := QNMResidueAllPositions.actual_mode_disk_ready ell hell width_pos hX
  obtain ⟨N0,hcut⟩ := index_cutoff ell (max Rs (max Ra (4*‖gamma ell‖+2))) 1
  refine ⟨N0,CS,hCS,?_⟩
  intro n hn z hz
  have hc := hcut n hn
  have hrs := (le_max_left _ _).trans hc.1
  have hra := (le_max_left _ _).trans ((le_max_right _ _).trans hc.1)
  have hrg : 4*‖gamma ell‖+2≤realCenter n := (le_max_right _ _).trans ((le_max_right _ _).trans hc.1)
  have ha := (hA (realCenter n) hra).1
  have hro := PhysicalIncidenceN1.real_cutoff ell width_pos hc.2.1
  have he : AnalyticOnNhd ℂ (fun s=>zMode ell hell (realCenter n) s X-
      spatialSign X • QNMResidueAllPositions.mode ell hell (realCenter n) s X)
      (closedBall (-(realCenter n:ℂ)) (height+2)) := by
    intro s hs
    have hsn : ‖s+(realCenter n:ℂ)‖≤height+2 := by
      simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
    have hg := horizon_critical_outer_leg_disk width_pos.le hro hsn
    have h1 : 1≤‖s‖ := by linarith [hg.2.1,norm_nonneg (gamma ell)]
    have h2 : 2*‖gamma ell‖≤‖s‖ := by linarith [hg.2.1]
    have hconst : AnalyticAt ℂ (fun _ : ℂ=>spatialSign X) s := analyticAt_const
    exact (zmode_analytic ell hell (realCenter n) X (ha s hs) hg.2.2.1 (denominator_bound ell h1 h2).2).sub
      (hconst.smul (ha s hs))
  have hsub := root_unit_disk_contained n hz
  have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1)
    (he.differentiableOn.diffContOnCl_ball hsub) (fun w hw=>
      (hS (realCenter n) hrs w (show ‖w+(realCenter n:ℂ)‖≤height+2 by
        simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hsub (sphere_subset_closedBall hw))).2)
  simpa only [div_one] using hd

end RWZ.QNMParityTransfer
