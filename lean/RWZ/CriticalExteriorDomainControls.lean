import RWZ.CriticalExteriorDomain

namespace RWZ
open Real Complex Set Filter
open scoped Topology

theorem critical_exterior_domain_control_height :
    exteriorHeight π (π/2) = 1+Real.log (π/2) := by
  rw [exteriorHeight,show π-π/2=π/2 by ring,Real.cos_pi_div_two,Real.sin_pi_div_two]
  simp

/-- A periodic exponential reset would predict another zero trace at 3i*pi.
The actual principal-Log height instead has Im(rho)>2pi at every h>0. -/
theorem critical_exterior_domain_control_periodic_height (h : ℝ) (hh : 0 < h) :
    2*π < (exteriorComplexRho ((h:ℂ)+(3*π:ℝ)*Complex.I)).im := by
  have hX : 0 < ((h:ℂ)+(3*π:ℝ)*Complex.I).re := by simpa using hh
  have hy : 0 < ((h:ℂ)+(3*π:ℝ)*Complex.I).im := by simp; positivity
  have hc := critical_exterior_domain_coordinates _ hX hy
  have hφ := (exterior_height_interval hc.1).2.2
  simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
    Complex.I_im,Complex.I_re,mul_one,mul_zero,zero_add,add_zero] at hφ
  linarith

theorem critical_exterior_domain_control_periodic_zero_rejected :
    ¬ Tendsto (fun h : ℝ => exteriorComplexRho ((h:ℂ)+(3*π:ℝ)*Complex.I))
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) := by
  intro ht
  have hs := ht.norm.eventually_lt_const (by simpa only [norm_zero] using pi_pos)
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  obtain ⟨h,hh,hsmall⟩ := (hpos.and hs).exists
  have hbig := critical_exterior_domain_control_periodic_height h hh
  have hn := Complex.im_le_norm (exteriorComplexRho ((h:ℂ)+(3*π:ℝ)*Complex.I))
  linarith [pi_pos]

/-- The raw inverse's out-of-domain field assignment at i*pi is ONE.
The actual physical trace proved above is zero; the boundary value must not
be substituted for the within-RHP limit. -/
theorem critical_exterior_domain_control_boundary_assignment :
    exteriorComplexRho criticalExteriorDomainPoint = (1:ℂ) := by
  simp [criticalExteriorDomainPoint,exteriorComplexRho,exteriorUpperRho,
    exteriorHeightRoot,exteriorPolarRho,pi_pos]

theorem critical_exterior_domain_control_boundary_excluded :
    criticalExteriorDomainPoint ∉ exteriorRightHalfPlane ∧
      ¬ CriticalExteriorDomainLocal criticalExteriorDomainPoint := by
  constructor
  · simp [exteriorRightHalfPlane,criticalExteriorDomainPoint]
  · intro hi
    exact hi.2.1 (by simp [criticalExteriorDomainOffset])

/-- Field division totalizes the singular rational formula at rho=0.
This exact zero is not a physical regularity or limit theorem. -/
theorem critical_exterior_domain_control_field_zero (L : ℝ) :
    complexRWPotential L (0:ℂ) = 0 := by simp [complexRWPotential]

/-- The assigned radial point zero never solves the actual inverse equation
at any point in the open RHP. Local consumers require the proved nonzero rho. -/
theorem critical_exterior_domain_control_zero_not_inverse (X : ℂ) (hX : 0 < X.re) :
    criticalSourceZ (0:ℂ) ≠ Complex.exp (criticalExteriorDomainOffset X) := by
  intro he
  have hn := congrArg norm he
  simp [criticalSourceZ,criticalExteriorDomainOffset,criticalExteriorDomainPoint,Complex.norm_exp] at hn
  have hh := Real.one_lt_exp_iff.mpr hX
  linarith

theorem critical_exterior_domain_control_boundary_value_not_trace :
    ¬ ContinuousWithinAt exteriorComplexRho exteriorRightHalfPlane criticalExteriorDomainPoint := by
  intro hc
  letI := critical_exterior_domain_nonbot
  change Tendsto exteriorComplexRho criticalExteriorDomainApproach
    (𝓝 (exteriorComplexRho criticalExteriorDomainPoint)) at hc
  have ht : Tendsto exteriorComplexRho criticalExteriorDomainApproach (𝓝 (1:ℂ)) := by
    simpa only [critical_exterior_domain_control_boundary_assignment] using hc
  have hh := tendsto_nhds_unique critical_exterior_domain_rho_zero ht
  norm_num at hh

end RWZ
