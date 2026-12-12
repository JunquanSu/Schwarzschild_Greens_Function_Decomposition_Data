import RWZ.CriticalExteriorDomainLimit

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def criticalExteriorDomainOffset (X : ℂ) : ℂ := X-criticalExteriorDomainPoint
noncomputable def criticalExteriorDomainRadialLog (ρ : ℂ) : ℂ := ρ+Complex.log (1-ρ)

theorem critical_exterior_domain_offset_zero :
    Tendsto criticalExteriorDomainOffset criticalExteriorDomainApproach (𝓝 (0:ℂ)) := by
  have ht : Tendsto (fun X : ℂ => X) criticalExteriorDomainApproach (𝓝 criticalExteriorDomainPoint) :=
    nhdsWithin_le_nhds
  simpa only [criticalExteriorDomainOffset,sub_self] using ht.sub_const criticalExteriorDomainPoint

theorem critical_exterior_domain_rho_ne_zero (X : ℂ) (hX : 0 < X.re) : exteriorComplexRho X ≠ 0 :=
  exterior_slit_rho_ne_zero (exterior_complex_inverse X hX).1

theorem critical_exterior_domain_offset_ne_zero (X : ℂ) (hX : 0 < X.re) :
    criticalExteriorDomainOffset X ≠ 0 := by
  intro he
  have hh : X = criticalExteriorDomainPoint := sub_eq_zero.mp he
  rw [hh] at hX
  simpa [criticalExteriorDomainPoint] using hX

/-- Exact inverse relation for the fixed critical translate. Its use below
is supplemented by principal-strip uniqueness, not a periodic branch reset. -/
theorem critical_exterior_domain_source_inverse (X : ℂ) (hX : 0 < X.re) :
    criticalSourceZ (exteriorComplexRho X) = Complex.exp (criticalExteriorDomainOffset X) := by
  calc
    _ = -((exteriorComplexRho X-1)*Complex.exp (exteriorComplexRho X)) := by
      unfold criticalSourceZ; ring
    _ = -Complex.exp X := by rw [exterior_complex_exp_inverse X hX]
    _ = _ := by simp [criticalExteriorDomainOffset,criticalExteriorDomainPoint,Complex.exp_sub] <;> ring

theorem critical_exterior_domain_radial_log_zero :
    Tendsto (fun X : ℂ => criticalExteriorDomainRadialLog (exteriorComplexRho X))
      criticalExteriorDomainApproach (𝓝 (0:ℂ)) := by
  have hOne : Tendsto (fun X : ℂ => 1-exteriorComplexRho X) criticalExteriorDomainApproach (𝓝 (1:ℂ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℂ))).sub critical_exterior_domain_rho_zero
  have hc : ContinuousAt Complex.log (1:ℂ) :=
    (Complex.hasDerivAt_log (by norm_num [Complex.mem_slitPlane_iff])).continuousAt
  have ht : Tendsto (fun X : ℂ => Complex.log (1-exteriorComplexRho X))
      criticalExteriorDomainApproach (𝓝 (0:ℂ)) := by
    simpa only [Complex.log_one] using hc.tendsto.comp hOne
  simpa only [criticalExteriorDomainRadialLog,zero_add] using critical_exterior_domain_rho_zero.add ht

/-- Actual local principal-Log gluing on a full relative neighborhood.
Both logarithms are the existing principal branch. Equality of exponentials
alone is not used as a substitute for this strip-checked equality. -/
theorem critical_exterior_domain_local_log :
    ∀ᶠ X : ℂ in criticalExteriorDomainApproach,
      criticalExteriorDomainRadialLog (exteriorComplexRho X) = criticalExteriorDomainOffset X := by
  filter_upwards [critical_exterior_domain_positive,
    critical_exterior_domain_offset_zero.norm.eventually_lt_const (by norm_num : ‖(0:ℂ)‖ < 1),
    critical_exterior_domain_radial_log_zero.norm.eventually_lt_const (by norm_num : ‖(0:ℂ)‖ < 1)]
    with X hX hw hl
  have hne : (1:ℂ)-exteriorComplexRho X ≠ 0 := by
    intro he
    apply Complex.slitPlane_ne_zero (exterior_complex_inverse X hX).1
    linear_combination -he
  have hex : Complex.exp (criticalExteriorDomainRadialLog (exteriorComplexRho X)) =
      Complex.exp (criticalExteriorDomainOffset X) := by
    unfold criticalExteriorDomainRadialLog
    rw [Complex.exp_add,Complex.exp_log hne]
    have he : Complex.exp (exteriorComplexRho X)*(1-exteriorComplexRho X) =
        criticalSourceZ (exteriorComplexRho X) := by unfold criticalSourceZ; ring
    rw [he,critical_exterior_domain_source_inverse X hX]
  have hπ : (1:ℝ) < π := by linarith [Real.two_le_pi]
  have hli := (Complex.abs_im_le_norm (criticalExteriorDomainRadialLog (exteriorComplexRho X))).trans_lt hl
  have hwi := (Complex.abs_im_le_norm (criticalExteriorDomainOffset X)).trans_lt hw
  rcases abs_lt.mp hli with ⟨hl0,hl1⟩
  rcases abs_lt.mp hwi with ⟨hw0,hw1⟩
  exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith) (by linarith)
    (by linarith) (by linarith) hex

/-- Explicit primitive local inputs for the existing CriticalPotential API. -/
def CriticalExteriorDomainLocal (X : ℂ) : Prop :=
  exteriorComplexRho X ≠ 0 ∧ criticalExteriorDomainOffset X ≠ 0 ∧
    ‖exteriorComplexRho X‖ ≤ 1/8 ∧ ‖criticalExteriorDomainOffset X‖ ≤ 1/8 ∧
    criticalSourceZ (exteriorComplexRho X) = Complex.exp (criticalExteriorDomainOffset X) ∧
    criticalExteriorDomainRadialLog (exteriorComplexRho X) = criticalExteriorDomainOffset X

theorem critical_exterior_domain_eventually_local :
    ∀ᶠ X : ℂ in criticalExteriorDomainApproach, CriticalExteriorDomainLocal X := by
  filter_upwards [critical_exterior_domain_positive,critical_exterior_domain_local_log,
    critical_exterior_domain_rho_zero.norm.eventually_lt_const (by norm_num : ‖(0:ℂ)‖ < 1/8),
    critical_exterior_domain_offset_zero.norm.eventually_lt_const (by norm_num : ‖(0:ℂ)‖ < 1/8)]
    with X hX hlog hr hw
  exact ⟨critical_exterior_domain_rho_ne_zero X hX,critical_exterior_domain_offset_ne_zero X hX,
    hr.le,hw.le,critical_exterior_domain_source_inverse X hX,hlog⟩

/-- A genuine two-dimensional matching neighborhood, not one chosen axis.
Its radius depends only on the constructed spatial branch, not on frequency. -/
theorem critical_exterior_domain_local_region :
    ∃ ε : ℝ, 0 < ε ∧ ∀ X : ℂ, 0 < X.re → ‖X-criticalExteriorDomainPoint‖ < ε →
      CriticalExteriorDomainLocal X := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhdsWithin_iff.mp critical_exterior_domain_eventually_local
  refine ⟨ε,hε,?_⟩
  intro X hX hnorm
  exact hball ⟨by simpa only [mem_ball,dist_eq_norm] using hnorm,hX⟩

end RWZ
