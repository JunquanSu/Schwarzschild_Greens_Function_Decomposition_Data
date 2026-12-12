import RWZ.LowFrequencyBranchFirstFreePrimitive

namespace RWZ.LowFrequencyBranchFirst.FreePath
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology Interval

/-- Exact transported FREE kernel, including BOTH finite endpoints and
the full inverse tangent 1/(s*i*sigma). It is not Kfree(s*r_u)/s. -/
theorem actual_free_endpoint_identity (ell : ℕ) {s : ℂ} (hs : s≠0) {A σ : ℝ}
    (hA : 0 < A) (hσ : σ=1 ∨ σ= -1)
    (hp : ∀ a : ℝ,(lowFrequencyAmplitudeComplexPolynomial ell).eval
      (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ a))≠0) (t u : ℝ) :
    Far.freeRayKernel ell s A σ t u=
      (SphericalVolterraPrimitive.kernel ell (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ u))-
        (SphericalVolterraPrimitive.freeMode ell (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ u))/
          SphericalVolterraPrimitive.freeMode ell (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ t)))^2*
        SphericalVolterraPrimitive.kernel ell (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ t)))/(s*speed σ) := by
  have hZ (a : ℝ) : exteriorRayPoint A 0 σ a ∈ exteriorAnalyticDomain := Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ a).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA)
  have hr (a : ℝ) : exteriorAnalyticRho (exteriorRayPoint A 0 σ a)≠0 :=
    exterior_slit_rho_ne_zero (exterior_analytic_inverse _ (hZ a)).1
  have hf := Far.actual_free_mode_nonzero ell hs (hZ t) (hp t)
  have hspeed : speed σ≠0 := by rcases hσ with rfl|rfl <;> simp [speed]
  rw [actual_free_primitive_integral ell hs hA hσ hp t u,
    closed_kernel_primitive ell (mul_ne_zero hs (hr u)) (hp u),
    closed_kernel_primitive ell (mul_ne_zero hs (hr t)) (hp t)]
  simp only [div_pow]
  field_simp [hf,hs,hspeed,SphericalVolterraPrimitive.constant_nonzero ell]
  ring

/-- Natural polynomial guards are discharged for the actual NIA rays.
This is a comparison-kernel identity, not a physical branch slope. -/
theorem actual_nia_endpoint_identity (ell : ℕ) (_hell : 2 ≤ ell) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ σ : ℝ, (σ=1 ∨ σ= -1) → ∀ t u : ℝ,
      Far.freeRayKernel ell (-(ν:ℂ)) A σ t u=
        (SphericalVolterraPrimitive.kernel ell (-(ν:ℂ)*exteriorAnalyticRho (exteriorRayPoint A 0 σ u))-
          (SphericalVolterraPrimitive.freeMode ell (-(ν:ℂ)*exteriorAnalyticRho (exteriorRayPoint A 0 σ u))/
            SphericalVolterraPrimitive.freeMode ell (-(ν:ℂ)*exteriorAnalyticRho (exteriorRayPoint A 0 σ t)))^2*
          SphericalVolterraPrimitive.kernel ell (-(ν:ℂ)*exteriorAnalyticRho (exteriorRayPoint A 0 σ t)))/
          ((-(ν:ℂ))*speed σ) := by
  filter_upwards [self_mem_nhdsWithin,low_frequency_amplitude_lateral_sheet_reference_nonzero ell A] with ν hν hroot
  intro σ hσ t u
  apply actual_free_endpoint_identity ell (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (show ν≠0 from ne_of_gt hν))) hA hσ
  intro a
  apply hroot _ (Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ a).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA))
  simp [exterior_ray_re]

end RWZ.LowFrequencyBranchFirst.FreePath
