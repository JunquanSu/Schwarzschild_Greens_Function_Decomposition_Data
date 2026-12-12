import RWZ.LowFrequencyAmplitudeVerticalState
import RWZ.LowFrequencyAmplitudeApproach

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

noncomputable def lowFrequencyAmplitudeOriginAnchor (ell : ℕ) (σ : ℝ) : RadialState :=
  (lowFrequencyAmplitudeVerticalZeroProfile ell 1 σ 0,lowFrequencyAmplitudeVerticalZeroFirst ell 1 σ 0)

noncomputable def lowFrequencyAmplitudeOriginState (ell : ℕ) (σ X : ℝ) : RadialState :=
  physicalRadialPropagator (physicalPotential .axial ell) 0 1 X (lowFrequencyAmplitudeOriginAnchor ell σ)

theorem low_frequency_amplitude_actual_origin_anchor_limit (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun ν : ℝ => (-(ν:ℂ))^ell • ContinuedUP.state .axial ell σ (-(ν:ℂ)) 1)
      (𝓝[>] 0) (𝓝 (lowFrequencyAmplitudeOriginAnchor ell σ)) := by
  have h := low_frequency_amplitude_actual_vertical_rows_profile_limit ell hell
    (A:=1) hσ (by norm_num : (0:ℝ)≤0) (hA:=by norm_num)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ν hν
  have hn : -(ν:ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν.ne')
  have hd : 0 ≤ (damping (-(ν:ℂ)) σ).re := by simp [damping,speed,Complex.mul_re]
  rw [ContinuedUP.state_eq_spatial .axial ell hell hσ hn hd (by norm_num : (0:ℝ)<1)]
  simp only [Prod.smul_mk,smul_eq_mul,RightJost.value,RightJost.first,exteriorRayPoint,
    zero_mul,mul_zero,Complex.ofReal_zero,Complex.ofReal_one,add_zero]

/-- Actual negative-frequency state limit at EVERY finite real X. It uses
the actual two-row ray limit and finite propagation; no target static mode
or normalization constant is supplied as an assumption. -/
theorem low_frequency_amplitude_actual_origin_state_limit (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X : ℝ) :
    Tendsto (fun ν : ℝ => (-(ν:ℂ))^ell • ContinuedUP.state .axial ell σ (-(ν:ℂ)) X)
      (𝓝[>] 0) (𝓝 (lowFrequencyAmplitudeOriginState ell σ X)) := by
  have ht : Tendsto (fun ν : ℝ => -(ν:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero,neg_zero] using
      (Complex.continuous_ofReal.neg.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hP := ((physical_radial_propagator_entire
    (physical_potential_properties .axial ell hell).1 1 X).continuous.tendsto 0).comp ht
  have hc : Continuous (fun q : (RadialState →L[ℂ] RadialState) × RadialState => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have h := (hc.tendsto (physicalRadialPropagator (physicalPotential .axial ell) 0 1 X,
    lowFrequencyAmplitudeOriginAnchor ell σ)).comp
      (hP.prodMk_nhds (low_frequency_amplitude_actual_origin_anchor_limit ell hell hσ))
  change Tendsto (fun ν : ℝ => physicalRadialPropagator (physicalPotential .axial ell) (-(ν:ℂ)) 1 X
      ((-(ν:ℂ))^ell • ContinuedUP.state .axial ell σ (-(ν:ℂ)) 1)) _ _ at h
  simpa only [low_frequency_amplitude_scaled_state_transport] using h

/-- The exact actual reflected-frequency basis W forces the derived
negative-frequency limit into the established static decaying line.
Nonzero amplitude and the full-G quotient still require separate proofs. -/
theorem low_frequency_amplitude_actual_origin_static_wronskian_zero (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X : ℝ) :
    wronskian (lowFrequencyActualStaticUPState .axial ell X).1 (lowFrequencyActualStaticUPState .axial ell X).2
      (lowFrequencyAmplitudeOriginState ell σ X).1 (lowFrequencyAmplitudeOriginState ell σ X).2 = 0 := by
  have hp := low_frequency_amplitude_actual_positive_state .axial ell hell (RightJost.opposite_direction hσ) X
  have hn := low_frequency_amplitude_actual_origin_state_limit ell hell hσ X
  have hW := (hp.fst_nhds.mul hn.snd_nhds).sub (hn.fst_nhds.mul hp.snd_nhds)
  have ht : Tendsto (fun ν : ℝ => (ν:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hR := ((ht.pow ell).mul (ht.neg.pow ell)).mul (ht.const_mul (2:ℂ))
  simp only [mul_zero] at hR
  have he : (fun ν : ℝ => ((ν:ℂ)^ell • ContinuedUP.state .axial ell (-σ) (ν:ℂ) X).1*
      ((-(ν:ℂ))^ell • ContinuedUP.state .axial ell σ (-(ν:ℂ)) X).2-
      ((-(ν:ℂ))^ell • ContinuedUP.state .axial ell σ (-(ν:ℂ)) X).1*
      ((ν:ℂ)^ell • ContinuedUP.state .axial ell (-σ) (ν:ℂ) X).2) =ᶠ[𝓝[>] 0]
      (fun ν : ℝ => (ν:ℂ)^ell*(-(ν:ℂ))^ell*(2*(ν:ℂ))) := by
    filter_upwards [self_mem_nhdsWithin] with ν hν
    have h := ContinuedUP.global_basis_W .axial ell hell hσ
      (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν.ne'))
      (by simp [damping,speed,Complex.mul_re]) X
    simp only [neg_neg] at h
    change (ν:ℂ)^ell*ContinuedUP.value .axial ell (-σ) (ν:ℂ) X*
        ((-(ν:ℂ))^ell*ContinuedUP.first .axial ell σ (-(ν:ℂ)) X)-
      (-(ν:ℂ))^ell*ContinuedUP.value .axial ell σ (-(ν:ℂ)) X*
        ((ν:ℂ)^ell*ContinuedUP.first .axial ell (-σ) (ν:ℂ) X) = _
    dsimp only [wronskian] at h
    linear_combination ((ν:ℂ)^ell*(-(ν:ℂ))^ell)*h
  have hz := tendsto_nhds_unique (hW.congr' he) hR
  have hc : lowFrequencyActualUPConstant ell ≠ 0 := by
    unfold lowFrequencyActualUPConstant
    exact_mod_cast (Nat.doubleFactorial_pos (2*ell-1)).ne'
  have heq : lowFrequencyActualUPConstant ell*
      wronskian (lowFrequencyActualStaticUPState .axial ell X).1 (lowFrequencyActualStaticUPState .axial ell X).2
        (lowFrequencyAmplitudeOriginState ell σ X).1 (lowFrequencyAmplitudeOriginState ell σ X).2=0 := by
    change (lowFrequencyActualUPConstant ell*(lowFrequencyActualStaticUPState .axial ell X).1)*
        (lowFrequencyAmplitudeOriginState ell σ X).2-
      (lowFrequencyAmplitudeOriginState ell σ X).1*
        (lowFrequencyActualUPConstant ell*(lowFrequencyActualStaticUPState .axial ell X).2)=0 at hz
    dsimp only [wronskian]
    linear_combination hz
  exact (mul_eq_zero.mp heq).resolve_left hc

end RWZ
