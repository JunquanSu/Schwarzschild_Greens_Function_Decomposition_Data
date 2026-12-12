import RWZ.ExteriorMatchingEndpointTransferSeedClient

namespace RWZ.ExteriorMatchingEndpoint
open Set Filter Metric Complex
open scoped Topology

theorem lifted_column_analytic_left (first b : Bool) :
    AnalyticOnNhd ℂ (besselFramePerturbationRow first b) {z : ℂ | z.re < 0} := by
  have hU : IsOpen {z : ℂ | z.re < 0} := isOpen_lt Complex.continuous_re continuous_const
  apply DifferentiableOn.analyticOnNhd _ hU
  intro z hz
  have hs : -z ∈ Complex.slitPlane := Or.inl (by simpa using neg_pos.mpr (show z.re < 0 from hz))
  cases first
  · exact (bessel_frame_perturbation_column_hasDerivAt b hs).differentiableAt.differentiableWithinAt
  · exact (bessel_frame_perturbation_first_hasDerivAt b hs).differentiableAt.differentiableWithinAt

/-- The actual selected initial coordinate family is holomorphic on a
neighborhood of the entire fixed frequency disk. The spatial geometry
is fixed during differentiation; no real-axis-only error is used. -/
theorem physical_initial_coordinates_analytic (ell : ℕ) (hell : 2 ≤ ell)
    {a R B : ℝ} (ha : 0 < a) (hR8 : 8*(a+1) ≤ R)
    (hRf : besselAffineFrameDiskCutoff a ≤ R) (hB : ExteriorCollar.farHeight < B) :
    AnalyticOnNhd ℂ (physicalInitialCoordinates ell a R B) (closedBall (-(R:ℂ)) a) := by
  intro s hs
  have hnorm : ‖s+(R:ℂ)‖ ≤ a := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
  have hz := bessel_affine_frame_disk_strip ha.le hRf hnorm (bessel_affine_frame_endpoint_time true R)
  change BesselAffineFrameStrip (affineBesselPoint s R (-Real.sqrt R)) at hz
  have hzleft : (affineBesselPoint s R (-Real.sqrt R)).re < 0 := by linarith [hz.2]
  have hpoint : AnalyticOnNhd ℂ (fun v => affineBesselPoint v R (-Real.sqrt R)) univ :=
    (by unfold affineBesselPoint; fun_prop : DifferentiableOn ℂ (fun v => affineBesselPoint v R (-Real.sqrt R)) univ).analyticOnNhd isOpen_univ
  have hrow (first b : Bool) : AnalyticAt ℂ
      (fun v => besselFramePerturbationRow first b (affineBesselPoint v R (-Real.sqrt R))) s :=
    (lifted_column_analytic_left first b _ hzleft).comp
      (f := fun v : ℂ => affineBesselPoint v R (-Real.sqrt R)) (hpoint s (mem_univ s))
  have hψ := transfer_state_analytic ell hell ha hR8 hB (-Real.sqrt R) s hs
  have hψ0 : AnalyticAt ℂ (fun v => (transferState ell a R B v (-Real.sqrt R)).1) s := analyticAt_fst.comp hψ
  have hψ1 : AnalyticAt ℂ (fun v => (transferState ell a R B v (-Real.sqrt R)).2) s := analyticAt_snd.comp hψ
  have heq : physicalInitialCoordinates ell a R B = fun v =>
      ((besselFramePerturbationRow false true (affineBesselPoint v R (-Real.sqrt R))*(transferState ell a R B v (-Real.sqrt R)).2-
        besselFramePerturbationRow true true (affineBesselPoint v R (-Real.sqrt R))*(transferState ell a R B v (-Real.sqrt R)).1)/2,
       (besselFramePerturbationRow true false (affineBesselPoint v R (-Real.sqrt R))*(transferState ell a R B v (-Real.sqrt R)).1-
        besselFramePerturbationRow false false (affineBesselPoint v R (-Real.sqrt R))*(transferState ell a R B v (-Real.sqrt R)).2)/2) := by
    funext v
    exact bessel_frame_perturbation_inverse_apply _ _
  rw [heq]
  have hc : AnalyticAt ℂ (fun _ : ℂ => (2:ℂ)⁻¹) s := analyticAt_const
  have h0 := (((hrow false true).mul hψ1).sub ((hrow true true).mul hψ0)).mul hc
  have h1 := (((hrow true false).mul hψ0).sub ((hrow false false).mul hψ1)).mul hc
  simpa only [div_eq_mul_inv] using h0.prod h1

end RWZ.ExteriorMatchingEndpoint
