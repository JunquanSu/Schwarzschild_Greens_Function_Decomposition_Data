import RWZ.LowFrequencyAmplitudeState

namespace RWZ
open Set Filter
open scoped Topology

theorem low_frequency_amplitude_scaled_state_transport (p : Parity) (ell : ℕ)
    (σ : ℝ) (s : ℂ) (X : ℝ) :
    physicalRadialPropagator (physicalPotential p ell) s 1 X
      (s^ell • ContinuedUP.state p ell σ s 1) = s^ell • ContinuedUP.state p ell σ s X := by
  rw [map_smul,ContinuedUP.state_initial]
  rfl

/-- Actual RW scaled-UP state, at every finite real X, on the genuine
closed complex cone. The second component is the ordinary spatial derivative. -/
theorem low_frequency_amplitude_actual_rw_state_limit (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X : ℝ) :
    Tendsto (fun a : LowFrequencyAmplitudeCone ell => a.val^ell • ContinuedUP.state .axial ell σ a.val X)
      (𝓝[{a : LowFrequencyAmplitudeCone ell | a.val ≠ 0 ∧ 0 ≤ (ExteriorJost.damping a.val σ).re}]
        (lowFrequencyAmplitudeConeZero ell))
      (𝓝 (lowFrequencyActualUPConstant ell • lowFrequencyActualStaticUPState .axial ell X)) := by
  have hP := (((physical_radial_propagator_entire
    (physical_potential_properties .axial ell hell).1 1 X).continuous.comp
    continuous_subtype_val).tendsto (lowFrequencyAmplitudeConeZero ell)).mono_left
      (nhdsWithin_le_nhds (s:={a : LowFrequencyAmplitudeCone ell |
        a.val ≠ 0 ∧ 0 ≤ (ExteriorJost.damping a.val σ).re}))
  have hc : Continuous (fun p : (RadialState →L[ℂ] RadialState) × RadialState => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have h := (hc.tendsto (physicalRadialPropagator (physicalPotential .axial ell) 0 1 X,
    lowFrequencyActualUPConstant ell • lowFrequencyActualStaticUPState .axial ell 1)).comp
      (hP.prodMk_nhds (low_frequency_amplitude_actual_rw_anchor_limit ell hell hσ))
  change Tendsto (fun a : LowFrequencyAmplitudeCone ell =>
    physicalRadialPropagator (physicalPotential .axial ell) a.val 1 X
      (a.val^ell • ContinuedUP.state .axial ell σ a.val 1)) _
    (𝓝 (physicalRadialPropagator (physicalPotential .axial ell) 0 1 X
      (lowFrequencyActualUPConstant ell • lowFrequencyActualStaticUPState .axial ell 1))) at h
  simp_rw [low_frequency_amplitude_scaled_state_transport] at h
  simpa only [map_smul,
    low_frequency_actual_static_up_transport .axial ell hell X] using h

theorem low_frequency_amplitude_actual_rw_rows_limit (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X : ℝ) :
    Tendsto (fun a : LowFrequencyAmplitudeCone ell =>
      (a.val^ell*ContinuedUP.value .axial ell σ a.val X,
       a.val^ell*deriv (ContinuedUP.value .axial ell σ a.val) X))
      (𝓝[{a : LowFrequencyAmplitudeCone ell | a.val ≠ 0 ∧ 0 ≤ (ExteriorJost.damping a.val σ).re}]
        (lowFrequencyAmplitudeConeZero ell))
      (𝓝 (lowFrequencyActualUPConstant ell*(staticInfinityMode .axial ell X:ℂ),
        lowFrequencyActualUPConstant ell*(((deriv (staticInfinityMode .axial ell) X:ℝ):ℂ)))) := by
  simpa only [lowFrequencyActualStaticUPState,ContinuedUP.value_derivative .axial ell hell,
    Prod.smul_mk,smul_eq_mul] using low_frequency_amplitude_actual_rw_state_limit ell hell hσ X

end RWZ
