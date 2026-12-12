import RWZ.LowFrequencyAmplitudeStaticMatch

namespace RWZ
open Set Filter
open scoped Topology

theorem low_frequency_amplitude_nonzero_transfer_column (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ B : ℝ, 0 ≤ B ∧
      (physicalRadialPropagator (physicalPotential .axial ell) 0 1 B (0,1)).1 ≠ 0 := by
  by_contra! hn
  let f := fun B => (physicalRadialPropagator (physicalPotential .axial ell) 0 1 B (0,1)).1
  have hd : HasDerivAt f 1 1 := by
    have h := (physical_radial_propagator_derivative
      (physical_potential_properties .axial ell hell).1 0 1 1 (0,1)).fst
    simpa [f,physical_radial_propagator_initial] using h
  have he : f =ᶠ[𝓝 1] (fun _ => (0:ℂ)) := by
    filter_upwards [eventually_gt_nhds (by norm_num : (0:ℝ)<1)] with B hB
    exact hn B hB.le
  have hz : HasDerivAt f 0 1 := (hasDerivAt_const (1:ℝ) (0:ℂ)).congr_of_eventuallyEq he
  have := hd.unique hz
  exact one_ne_zero this

theorem low_frequency_amplitude_up_scaled_column (ell : ℕ) (σ : ℝ) (s : ℂ) (X : ℝ) :
    s^ell*ContinuedUP.value .axial ell σ s X =
      (physicalRadialPropagator (physicalPotential .axial ell) s 1 X (1,0)).1*
        (s^ell*ContinuedUP.value .axial ell σ s 1)+
      (physicalRadialPropagator (physicalPotential .axial ell) s 1 X (0,1)).1*
        (s^ell*ContinuedUP.first .axial ell σ s 1) := by
  have hi := ContinuedUP.state_initial .axial ell σ s
  have ht : ContinuedUP.state .axial ell σ s X =
      physicalRadialPropagator (physicalPotential .axial ell) s 1 X
        (ContinuedUP.state .axial ell σ s 1) := by
    rw [hi]
    rfl
  change s^ell*(ContinuedUP.state .axial ell σ s X).1 = _
  rw [ht,physical_radial_propagator_columns]
  change s^ell*((ContinuedUP.value .axial ell σ s 1)*_+
    (ContinuedUP.first .axial ell σ s 1)*_) = _
  ring

/-- Both rows at the fixed anchor, from two actual value limits and a
nonzero finite-interval transfer column. No derivative matching premise. -/
theorem low_frequency_amplitude_actual_rw_anchor_limit (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun a : LowFrequencyAmplitudeCone ell => a.val^ell • ContinuedUP.state .axial ell σ a.val 1)
      (𝓝[{a : LowFrequencyAmplitudeCone ell | a.val ≠ 0 ∧ 0 ≤ (ExteriorJost.damping a.val σ).re}]
        (lowFrequencyAmplitudeConeZero ell))
      (𝓝 (lowFrequencyActualUPConstant ell • lowFrequencyActualStaticUPState .axial ell 1)) := by
  obtain ⟨B,hB,hcol⟩ := low_frequency_amplitude_nonzero_transfer_column ell hell
  let V := physicalPotential .axial ell
  let L := 𝓝[{a : LowFrequencyAmplitudeCone ell | a.val ≠ 0 ∧ 0 ≤ (ExteriorJost.damping a.val σ).re}]
    (lowFrequencyAmplitudeConeZero ell)
  have hp (v : RadialState) : Tendsto
      (fun a : LowFrequencyAmplitudeCone ell => (physicalRadialPropagator V a.val 1 B v).1) L
      (𝓝 ((physicalRadialPropagator V 0 1 B v).1)) := by
    have hc : Continuous (fun s => (physicalRadialPropagator V s 1 B v).1) :=
      ((physical_radial_propagator_entire (physical_potential_properties .axial ell hell).1 1 B).continuous.clm_apply continuous_const).fst
    exact ((hc.comp continuous_subtype_val).tendsto (lowFrequencyAmplitudeConeZero ell)).mono_left nhdsWithin_le_nhds
  have h1 := low_frequency_amplitude_actual_rw_value_limit ell hell hσ (by norm_num : (0:ℝ)≤1)
  have hBv := low_frequency_amplitude_actual_rw_value_limit ell hell hσ hB
  have hd := (hBv.sub ((hp (1,0)).mul h1)).div (hp (0,1)) hcol
  have hstatic := congrArg Prod.fst (low_frequency_actual_static_up_transport .axial ell hell B)
  rw [lowFrequencyActualStaticUPState,physical_radial_propagator_columns] at hstatic
  change (staticInfinityMode .axial ell 1:ℂ)*_+
    (((deriv (staticInfinityMode .axial ell) 1:ℝ):ℂ))*_ = (staticInfinityMode .axial ell B:ℂ) at hstatic
  have heq : (lowFrequencyActualUPConstant ell*(staticInfinityMode .axial ell B:ℂ)-
      (physicalRadialPropagator V 0 1 B (1,0)).1*
        (lowFrequencyActualUPConstant ell*(staticInfinityMode .axial ell 1:ℂ)))/
        (physicalRadialPropagator V 0 1 B (0,1)).1 =
      lowFrequencyActualUPConstant ell*(((deriv (staticInfinityMode .axial ell) 1:ℝ):ℂ)) := by
    apply (div_eq_iff hcol).mpr
    rw [←hstatic]
    ring
  rw [heq] at hd
  have hcne : ∀ᶠ a : LowFrequencyAmplitudeCone ell in L,
      (physicalRadialPropagator V a.val 1 B (0,1)).1 ≠ 0 := (hp (0,1)).eventually_ne hcol
  have hd' : Tendsto (fun a : LowFrequencyAmplitudeCone ell =>
      a.val^ell*ContinuedUP.first .axial ell σ a.val 1) L
      (𝓝 (lowFrequencyActualUPConstant ell*(((deriv (staticInfinityMode .axial ell) 1:ℝ):ℂ)))) := by
    apply hd.congr'
    filter_upwards [hcne] with a ha
    apply (div_eq_iff ha).mpr
    dsimp only
    rw [low_frequency_amplitude_up_scaled_column]
    ring
  exact h1.prodMk_nhds hd'

end RWZ
