import RWZ.LowFrequencyAmplitudePolar

namespace RWZ
open Set Filter
open scoped Topology

/-- F4 actual leading amplitude facade, RW and Z, both ordinary spatial
rows, all integer ell>=2 and every finite real observer. The approach is a
genuine closed complex right-sector bank cone, not just real positive s.
Neither the desired amplitude nor a branch-strength/error bound is a premise. -/
theorem low_frequency_amplitude_actual_state_limit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X : ℝ) :
    Tendsto (fun a : LowFrequencyAmplitudeCone ell => a.val^ell • ContinuedUP.state p ell σ a.val X)
      (𝓝[{a : LowFrequencyAmplitudeCone ell | a.val ≠ 0 ∧ 0 ≤ (ExteriorJost.damping a.val σ).re}]
        (lowFrequencyAmplitudeConeZero ell))
      (𝓝 (lowFrequencyActualUPConstant ell • lowFrequencyActualStaticUPState p ell X)) := by
  have ha : Tendsto (fun a : LowFrequencyAmplitudeCone ell => a.val^ell • ContinuedUP.state p ell σ a.val 1)
      (𝓝[{a : LowFrequencyAmplitudeCone ell | a.val ≠ 0 ∧ 0 ≤ (ExteriorJost.damping a.val σ).re}]
        (lowFrequencyAmplitudeConeZero ell))
      (𝓝 (lowFrequencyActualUPConstant ell • lowFrequencyActualStaticUPState p ell 1)) := by
    cases p
    · exact low_frequency_amplitude_actual_rw_anchor_limit ell hell hσ
    · exact low_frequency_amplitude_actual_polar_anchor_limit ell hell hσ
  have hP := (((physical_radial_propagator_entire
    (physical_potential_properties p ell hell).1 1 X).continuous.comp
    continuous_subtype_val).tendsto (lowFrequencyAmplitudeConeZero ell)).mono_left
      (nhdsWithin_le_nhds (s:={a : LowFrequencyAmplitudeCone ell |
        a.val ≠ 0 ∧ 0 ≤ (ExteriorJost.damping a.val σ).re}))
  have hc : Continuous (fun q : (RadialState →L[ℂ] RadialState) × RadialState => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have h := (hc.tendsto (physicalRadialPropagator (physicalPotential p ell) 0 1 X,
    lowFrequencyActualUPConstant ell • lowFrequencyActualStaticUPState p ell 1)).comp
      (hP.prodMk_nhds ha)
  change Tendsto (fun a : LowFrequencyAmplitudeCone ell =>
    physicalRadialPropagator (physicalPotential p ell) a.val 1 X
      (a.val^ell • ContinuedUP.state p ell σ a.val 1)) _
    (𝓝 (physicalRadialPropagator (physicalPotential p ell) 0 1 X
      (lowFrequencyActualUPConstant ell • lowFrequencyActualStaticUPState p ell 1))) at h
  simp_rw [low_frequency_amplitude_scaled_state_transport] at h
  simpa only [map_smul,low_frequency_actual_static_up_transport p ell hell X] using h

theorem low_frequency_amplitude_actual_rows_limit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X : ℝ) :
    Tendsto (fun a : LowFrequencyAmplitudeCone ell =>
      (a.val^ell*ContinuedUP.value p ell σ a.val X,
       a.val^ell*deriv (ContinuedUP.value p ell σ a.val) X))
      (𝓝[{a : LowFrequencyAmplitudeCone ell | a.val ≠ 0 ∧ 0 ≤ (ExteriorJost.damping a.val σ).re}]
        (lowFrequencyAmplitudeConeZero ell))
      (𝓝 (lowFrequencyActualUPConstant ell*(staticInfinityMode p ell X:ℂ),
        lowFrequencyActualUPConstant ell*(((deriv (staticInfinityMode p ell) X:ℝ):ℂ)))) := by
  simpa only [lowFrequencyActualStaticUPState,ContinuedUP.value_derivative p ell hell,
    Prod.smul_mk,smul_eq_mul] using low_frequency_amplitude_actual_state_limit p ell hell hσ X

end RWZ
