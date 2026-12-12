import RWZ.LowFrequencyAmplitudeBankPolar

namespace RWZ
open Set Filter
open scoped Topology

/-- F4 actual leading amplitude facade, RW and Z, both ordinary spatial
rows, all integer ell>=2 and every finite real observer. The approach is a
genuine closed complex right-sector bank cone, not just real positive s.
Neither the desired amplitude nor a branch-strength/error bound is a premise. -/
theorem low_frequency_amplitude_bank_actual_state_limit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X : ℝ) :
    Tendsto (fun a : ℂ => a^ell • ContinuedUP.state p ell σ a X)
      (lowFrequencyAmplitudeBankFilter σ)
      (𝓝 (lowFrequencyActualUPConstant ell • lowFrequencyActualStaticUPState p ell X)) := by
  have ha : Tendsto (fun a : ℂ => a^ell • ContinuedUP.state p ell σ a 1)
      (lowFrequencyAmplitudeBankFilter σ)
      (𝓝 (lowFrequencyActualUPConstant ell • lowFrequencyActualStaticUPState p ell 1)) := by
    cases p
    · exact low_frequency_amplitude_bank_actual_rw_anchor_limit ell hell hσ
    · exact low_frequency_amplitude_bank_actual_polar_anchor_limit ell hell hσ
  have hP := ((physical_radial_propagator_entire
    (physical_potential_properties p ell hell).1 1 X).continuous.tendsto 0).comp
      (low_frequency_amplitude_bank_frequency_zero σ)
  have hc : Continuous (fun q : (RadialState →L[ℂ] RadialState) × RadialState => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have h := (hc.tendsto (physicalRadialPropagator (physicalPotential p ell) 0 1 X,
    lowFrequencyActualUPConstant ell • lowFrequencyActualStaticUPState p ell 1)).comp
      (hP.prodMk_nhds ha)
  change Tendsto (fun a : ℂ =>
    physicalRadialPropagator (physicalPotential p ell) a 1 X
      (a^ell • ContinuedUP.state p ell σ a 1)) _
    (𝓝 (physicalRadialPropagator (physicalPotential p ell) 0 1 X
      (lowFrequencyActualUPConstant ell • lowFrequencyActualStaticUPState p ell 1))) at h
  simp_rw [low_frequency_amplitude_scaled_state_transport] at h
  simpa only [map_smul,low_frequency_actual_static_up_transport p ell hell X] using h

theorem low_frequency_amplitude_bank_actual_rows_limit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X : ℝ) :
    Tendsto (fun a : ℂ =>
      (a^ell*ContinuedUP.value p ell σ a X,
       a^ell*deriv (ContinuedUP.value p ell σ a) X))
      (lowFrequencyAmplitudeBankFilter σ)
      (𝓝 (lowFrequencyActualUPConstant ell*(staticInfinityMode p ell X:ℂ),
        lowFrequencyActualUPConstant ell*(((deriv (staticInfinityMode p ell) X:ℝ):ℂ)))) := by
  simpa only [lowFrequencyActualStaticUPState,ContinuedUP.value_derivative p ell hell,
    Prod.smul_mk,smul_eq_mul] using low_frequency_amplitude_bank_actual_state_limit p ell hell hσ X

end RWZ
