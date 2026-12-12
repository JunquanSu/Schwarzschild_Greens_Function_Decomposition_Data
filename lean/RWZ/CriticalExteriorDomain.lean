import RWZ.CriticalExteriorDomainGluing

namespace RWZ
open Real Complex Set Filter
open scoped Topology

/-- The glued physical exterior inverse has the same actual critical limit. -/
theorem critical_exterior_domain_glued_rho_zero :
    Tendsto exteriorAnalyticRho criticalExteriorDomainApproach (𝓝 (0:ℂ)) := by
  apply critical_exterior_domain_rho_zero.congr'
  filter_upwards [critical_exterior_domain_positive] with X hX
  exact (exterior_analytic_rho_right X hX).symm

/-- Local CriticalPotential consumer; the genuine spatial domain is proved
unconditionally in the uniform-neighborhood theorem below. -/
theorem critical_exterior_domain_rw_local (ell : ℕ) (X : ℂ) (hX : 0 < X.re)
    (hloc : CriticalExteriorDomainLocal X) (ν : ℂ) (hν : ν ≠ 0) :
    sqrt ‖ν‖*‖ν*criticalExteriorDomainOffset X‖*sqrt ‖ν*criticalExteriorDomainOffset X‖*
      ‖exteriorPotential .axial ell X/ν^2-3/(4*(ν*criticalExteriorDomainOffset X)^2)‖ ≤
        4*(|multipoleL ell+3|+|multipoleL ell|+123)+30 := by
  rcases hloc with ⟨hρ,hw,hρsmall,hwsmall,hinv,hlog⟩
  rw [exteriorPotential,exterior_analytic_rho_right X hX,exteriorRadialQ]
  exact critical_rw_scaled_remainder (multipoleL ell) _ _ ν hρ hw hν hρsmall hwsmall hinv

theorem critical_exterior_domain_rw_scaled (ell : ℕ) :
    ∀ᶠ X : ℂ in criticalExteriorDomainApproach, ∀ ν : ℂ, ν ≠ 0 →
      sqrt ‖ν‖*‖ν*criticalExteriorDomainOffset X‖*sqrt ‖ν*criticalExteriorDomainOffset X‖*
        ‖exteriorPotential .axial ell X/ν^2-3/(4*(ν*criticalExteriorDomainOffset X)^2)‖ ≤
          4*(|multipoleL ell+3|+|multipoleL ell|+123)+30 := by
  filter_upwards [critical_exterior_domain_positive,critical_exterior_domain_eventually_local] with X hX hloc
  exact fun ν hν => critical_exterior_domain_rw_local ell X hX hloc ν hν

/-- Uniform two-dimensional physical neighborhood, with a radius independent
of BOTH the angular multipole and the nonzero scaling frequency. Gravitational
ell>=2 is included; the existing local rational estimate also permits 0,1.
This is a spatial potential estimate, not frequency/Jost matching. -/
theorem critical_exterior_domain_rw_uniform :
    ∃ ε : ℝ, 0 < ε ∧ ∀ X : ℂ, 0 < X.re → ‖X-criticalExteriorDomainPoint‖ < ε →
      ∀ ell : ℕ, ∀ ν : ℂ, ν ≠ 0 →
        sqrt ‖ν‖*‖ν*criticalExteriorDomainOffset X‖*sqrt ‖ν*criticalExteriorDomainOffset X‖*
          ‖exteriorPotential .axial ell X/ν^2-3/(4*(ν*criticalExteriorDomainOffset X)^2)‖ ≤
            4*(|multipoleL ell+3|+|multipoleL ell|+123)+30 := by
  obtain ⟨ε,hε,hregion⟩ := critical_exterior_domain_local_region
  exact ⟨ε,hε,fun X hX hnorm ell ν hν =>
    critical_exterior_domain_rw_local ell X hX (hregion X hX hnorm) ν hν⟩

theorem critical_exterior_domain_rw_unscaled_uniform :
    ∃ ε : ℝ, 0 < ε ∧ ∀ X : ℂ, 0 < X.re → ‖X-criticalExteriorDomainPoint‖ < ε →
      ∀ ell : ℕ,
        ‖criticalExteriorDomainOffset X‖*sqrt ‖criticalExteriorDomainOffset X‖*
          ‖exteriorPotential .axial ell X-3/(4*(criticalExteriorDomainOffset X)^2)‖ ≤
            4*(|multipoleL ell+3|+|multipoleL ell|+123)+30 := by
  obtain ⟨ε,hε,hb⟩ := critical_exterior_domain_rw_uniform
  refine ⟨ε,hε,?_⟩
  intro X hX hnorm ell
  simpa only [norm_one,sqrt_one,one_mul,one_pow,div_one] using hb X hX hnorm ell 1 one_ne_zero

end RWZ
