import RWZ.QNMFloquetResiduePhysicalColumns

namespace RWZ.QNMFloquetResiduePhysical
open Complex Set Filter ExteriorJost
open scoped Topology

theorem up_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ=-1) (h : ℝ) {s : ℂ} (hs : s∈rayDampingDomain σ) :
    AnalyticAt ℂ (upState p ell σ h) s := by
  exact (ContinuedUP.value_strict_analytic p ell hell hσ (-h) s hs).prod
    ((ContinuedUP.first_strict_analytic p ell hell hσ (-h) s hs).div
      analyticAt_id ((ContinuedUP.strict_subset_closed σ) hs).2)

theorem out_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell) (h : ℝ)
    {σ : ℝ} {s : ℂ} (hs : s∈rayDampingDomain σ) :
    AnalyticAt ℂ (outState p ell hell h) s := by
  have hm := full_kernel_canonical_rows_analytic (horizonArcExpansion p ell hell) (-h) (-σ)
    (opposite_bank hs)
  have h0 := hm.1.comp (f:=fun t : ℂ => -t) analyticAt_id.neg
  have h1 := hm.2.comp (f:=fun t : ℂ => -t) analyticAt_id.neg
  exact h0.prod (h1.div analyticAt_id ((ContinuedUP.strict_subset_closed σ) hs).2)

theorem gap_analytic (s : ℂ) : AnalyticAt ℂ gap s := by
  unfold gap horizonFloquetMultiplier
  fun_prop

theorem coefficient_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ=-1) (h : ℝ) {s : ℂ} (hs : s∈rayDampingDomain σ) :
    AnalyticAt ℂ (coefficient p ell hell σ h) s := by
  have hu := up_analytic p ell hell hσ h hs
  have hv := out_analytic p ell hell h hs
  have hu0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hu
  have hu1 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hu
  have hv0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hv
  have hv1 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hv
  exact ((hv0.mul hu1).sub (hv1.mul hu0)).div analyticAt_const (by norm_num)

/-- Both operator and outgoing state are analytic at fixed h. This is not
analyticity of a moving h(s), nor a high-frequency disk assertion. -/
theorem kappa_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ=-1) (h : ℝ) (hh : 0<h) {s : ℂ} (hs : s∈rayDampingDomain σ) :
    AnalyticAt ℂ (kappa p ell σ h) s := by
  have hu := up_analytic p ell hell hσ h hs
  have hpu : AnalyticAt ℂ (fun z => horizonMonodromyOperator p ell h z (upState p ell σ h z)) s := by
    have hdiff : DifferentiableOn ℂ (fun z => horizonMonodromyOperator p ell h z (upState p ell σ h z))
        (rayDampingDomain σ) := by
      intro z hz
      exact ((PhysicalIncidenceProjector.monodromy_analytic p ell hell hh z
        ((ContinuedUP.strict_subset_closed σ) hz).2).differentiableAt.clm_apply
          (up_analytic p ell hell hσ h hz).differentiableAt).differentiableWithinAt
    exact hdiff.analyticOnNhd (ray_damping_domain_open σ) s hs
  have hu0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hu
  have hu1 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hu
  have hv0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hpu
  have hv1 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hpu
  exact ((hu0.mul hv1).sub (hu1.mul hv0)).div analyticAt_const (by norm_num)

theorem factorization_germ (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} {s : ℂ} (hs : s∈rayDampingDomain σ) (h : ℝ) (hh : 0<h) :
    kappa p ell σ h =ᶠ[𝓝 s]
      (fun z => gap z*coefficient p ell hell σ h z*PhysicalIncidence.Ainc p ell hell σ z) := by
  filter_upwards [(ray_damping_domain_open σ).mem_nhds hs] with z hz
  exact physical_factorization p ell hell hz h hh

theorem kappa_derivative (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ=-1) {s : ℂ} (hs : s∈rayDampingDomain σ) (h : ℝ) (hh : 0<h)
    (hz : PhysicalIncidence.Ainc p ell hell σ s=0) :
    deriv (kappa p ell σ h) s=gap s*coefficient p ell hell σ h s*
      deriv (PhysicalIncidence.Ainc p ell hell σ) s :=
  QNMFloquetResidue.zero_factor_derivative (gap_analytic s).differentiableAt
    (coefficient_analytic p ell hell hσ h hs).differentiableAt
    (PhysicalIncidence.Ainc_strict_analytic p ell hell hσ s hs).differentiableAt
    hz (factorization_germ p ell hell hs h hh)

end RWZ.QNMFloquetResiduePhysical
