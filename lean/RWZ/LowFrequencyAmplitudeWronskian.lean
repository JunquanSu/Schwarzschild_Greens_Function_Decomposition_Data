import RWZ.LowFrequencyAmplitudeActual

namespace RWZ
open Set Filter
open scoped Topology

theorem low_frequency_amplitude_actual_fullW_limit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun a : LowFrequencyAmplitudeCone ell => a.val^ell*ContinuedUP.fullW p ell hell σ a.val)
      (𝓝[{a : LowFrequencyAmplitudeCone ell | a.val ≠ 0 ∧ 0 ≤ (ExteriorJost.damping a.val σ).re}]
        (lowFrequencyAmplitudeConeZero ell))
      (𝓝 (-lowFrequencyActualUPConstant ell*(staticInfinityNormalization ell:ℂ))) := by
  have ht : Tendsto (fun a : LowFrequencyAmplitudeCone ell => a.val)
      (𝓝[{a : LowFrequencyAmplitudeCone ell | a.val ≠ 0 ∧ 0 ≤ (ExteriorJost.damping a.val σ).re}]
        (lowFrequencyAmplitudeConeZero ell)) (𝓝 0) :=
    (continuous_subtype_val.tendsto (lowFrequencyAmplitudeConeZero ell)).mono_left nhdsWithin_le_nhds
  have hh := (low_frequency_actual_horizon_static_limit p ell hell 1).comp ht
  change Tendsto (fun a : LowFrequencyAmplitudeCone ell =>
    ((ContinuedUP.incoming p ell hell a.val).value 1,deriv (ContinuedUP.incoming p ell hell a.val).value 1)) _ _ at hh
  have hu := low_frequency_amplitude_actual_state_limit p ell hell hσ 1
  have h := (hh.fst_nhds.mul hu.snd_nhds).sub (hu.fst_nhds.mul hh.snd_nhds)
  have hw := congrArg (fun x : ℝ => (x:ℂ)) (static_infinity_actual_wronskian p ell hell 1)
  push_cast at hw
  have he : (staticInfinityHorizon p ell 1:ℂ)*
      (lowFrequencyActualUPConstant ell*(((deriv (staticInfinityMode p ell) 1:ℝ):ℂ)))-
        (lowFrequencyActualUPConstant ell*(staticInfinityMode p ell 1:ℂ))*
          (((deriv (staticInfinityHorizon p ell) 1:ℝ):ℂ)) =
      -lowFrequencyActualUPConstant ell*(staticInfinityNormalization ell:ℂ) := by
    linear_combination lowFrequencyActualUPConstant ell*hw
  change Tendsto (fun a : LowFrequencyAmplitudeCone ell =>
    (ContinuedUP.incoming p ell hell a.val).value 1*(a.val^ell*ContinuedUP.first p ell σ a.val 1)-
      (a.val^ell*ContinuedUP.value p ell σ a.val 1)*deriv (ContinuedUP.incoming p ell hell a.val).value 1) _ _ at h
  dsimp only [lowFrequencyActualStaticUPState,Prod.smul_mk,Prod.fst,Prod.snd,smul_eq_mul] at h
  rw [he] at h
  apply h.congr'
  exact Eventually.of_forall (fun a => by
    dsimp only
    rw [ContinuedUP.fullW_at p ell hell σ a.val 1]
    dsimp [wronskian]
    ring)

theorem low_frequency_amplitude_actual_fullW_eventually_ne_zero (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ a : LowFrequencyAmplitudeCone ell in
      𝓝[{a : LowFrequencyAmplitudeCone ell | a.val ≠ 0 ∧ 0 ≤ (ExteriorJost.damping a.val σ).re}]
        (lowFrequencyAmplitudeConeZero ell), ContinuedUP.fullW p ell hell σ a.val ≠ 0 := by
  have hn : -lowFrequencyActualUPConstant ell*(staticInfinityNormalization ell:ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (by
      unfold lowFrequencyActualUPConstant
      exact_mod_cast (Nat.doubleFactorial_pos (2*ell-1)).ne'))
      (Complex.ofReal_ne_zero.mpr (static_infinity_normalization_positive ell).ne')
  filter_upwards [(low_frequency_amplitude_actual_fullW_limit p ell hell hσ).eventually_ne hn] with a ha
  exact (mul_ne_zero_iff.mp ha).2

end RWZ
