import RWZ.LowFrequencyBranchFirstFreeEndpoint

namespace RWZ.LowFrequencyBranchFirst.FreePath
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

/-- The lower endpoint is retained as an actual comparison density.
Kernel factorization removes its apparent 1/s singularity. -/
noncomputable def endpointDensity (ell : ℕ) (s : ℂ) (A σ t u : ℝ) : ℂ :=
  speed σ*exteriorAnalyticRho (exteriorRayPoint A 0 σ t)*
    SphericalVolterraPrimitive.kernelUnit ell (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ t))*
    (SphericalVolterraPrimitive.freeMode ell (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ u))/
      SphericalVolterraPrimitive.freeMode ell (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ t)))^2*
    lowFrequencyAmplitudeSheetPerturbation ell s (exteriorRayPoint A 0 σ u)

/-- Exact physical two-tangent and free scaled-coordinate dictionary.
The first term is w'(u)*s*forcing(w(u)); the finite lower endpoint is
subtracted explicitly. No contour or slope conclusion is assumed. -/
theorem actual_free_density_dictionary (ell : ℕ) {s : ℂ} (hs : s≠0) {A σ : ℝ}
    (hA : 0 < A) (hσ : σ=1 ∨ σ= -1)
    (hp : ∀ a : ℝ,(lowFrequencyAmplitudeComplexPolynomial ell).eval
      (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ a))≠0) (t u : ℝ) :
    Far.freeRayKernel ell s A σ t u*
      ((speed σ)^2*lowFrequencyAmplitudeSheetPerturbation ell s (exteriorRayPoint A 0 σ u))=
      (s*speed σ*lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ u)))*
        (s*SphericalVolterraPrimitive.forcing ell (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ u)))-
          endpointDensity ell s A σ t u := by
  let r := exteriorAnalyticRho (exteriorRayPoint A 0 σ u)
  have hZ : exteriorRayPoint A 0 σ u ∈ exteriorAnalyticDomain := Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ u).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA)
  have hi := (exterior_analytic_inverse _ hZ).1
  have hr : r≠0 := exterior_slit_rho_ne_zero hi
  have hr1 : r-1≠0 := Complex.slitPlane_ne_zero hi
  have hF : lowFrequencyAmplitudeF r≠0 := by
    have hh : lowFrequencyAmplitudeF r=(r-1)/r := by unfold lowFrequencyAmplitudeF;field_simp
    rw [hh]
    exact div_ne_zero hr1 hr
  have hfo := Far.actual_free_forcing_dictionary ell hs hZ (hp u)
  change (SphericalVolterraPrimitive.kernel ell (s*r)/s)*
    lowFrequencyAmplitudeSheetPerturbation ell s (exteriorRayPoint A 0 σ u)/(s*lowFrequencyAmplitudeF r)=
      s*SphericalVolterraPrimitive.forcing ell (s*r) at hfo
  have hmain : (speed σ/s)*SphericalVolterraPrimitive.kernel ell (s*r)*
      lowFrequencyAmplitudeSheetPerturbation ell s (exteriorRayPoint A 0 σ u)=
      (s*speed σ*lowFrequencyAmplitudeF r)*(s*SphericalVolterraPrimitive.forcing ell (s*r)) := by
    rw [←hfo]
    field_simp [hs,hF]
    ring
  change _=(s*speed σ*lowFrequencyAmplitudeF r)*
    (s*SphericalVolterraPrimitive.forcing ell (s*r))-endpointDensity ell s A σ t u
  rw [←hmain,actual_free_endpoint_identity ell hs hA hσ hp t u,
    SphericalVolterraPrimitive.kernel_factor ell (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ t))]
  have hspeed : speed σ≠0 := by rcases hσ with rfl|rfl <;> simp [speed]
  unfold endpointDensity
  field_simp [hs,hspeed]
  ring

theorem actual_nia_free_density_dictionary (ell : ℕ) (_hell : 2 ≤ ell) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ σ : ℝ, (σ=1 ∨ σ= -1) → ∀ t u : ℝ,
      Far.freeRayKernel ell (-(ν:ℂ)) A σ t u*lowFrequencyAmplitudeVerticalR ell ν A σ u=
        ((-(ν:ℂ))*speed σ*lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ u)))*
          ((-(ν:ℂ))*SphericalVolterraPrimitive.forcing ell (-(ν:ℂ)*exteriorAnalyticRho (exteriorRayPoint A 0 σ u)))-
          endpointDensity ell (-(ν:ℂ)) A σ t u := by
  filter_upwards [self_mem_nhdsWithin,low_frequency_amplitude_lateral_sheet_reference_nonzero ell A] with ν hν hroot
  intro σ hσ t u
  apply actual_free_density_dictionary ell (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (show ν≠0 from ne_of_gt hν))) hA hσ
  intro a
  apply hroot _ (Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ a).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA))
  simp [exterior_ray_re]

end RWZ.LowFrequencyBranchFirst.FreePath
