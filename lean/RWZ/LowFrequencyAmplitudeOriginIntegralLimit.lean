import RWZ.LowFrequencyAmplitudeOriginIntegralBochner

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_origin_upper_integral_zero (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) {ε C : ℝ} (hε : 0 < ε)
    (hB : ∀ ν ∈ Icc 0 ε, ‖lowFrequencyAmplitudeOriginZeroIntegrand p ell hell T X Y ν‖ ≤ C) :
    Tendsto (fun b : ℝ => ∫ ν in (0:ℝ)..b, lowFrequencyAmplitudeOriginIntegrand p ell hell T X Y ν)
      (𝓝[>] 0) (𝓝 0) := by
  have hbound : ∀ᶠ b : ℝ in 𝓝[>] 0,
      ‖∫ ν in (0:ℝ)..b, lowFrequencyAmplitudeOriginIntegrand p ell hell T X Y ν‖ ≤ C*b := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds] with b hb hbε
    exact low_frequency_amplitude_origin_small_integral_bound p ell hell T X Y hB hb.le hbε.le
  have hlim : Tendsto (fun b : ℝ => C*b) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul (tendsto_id.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)))
  exact squeeze_zero_norm' hbound hlim

theorem low_frequency_amplitude_origin_lower_cutoff_limit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) {ε C b : ℝ} (hε : 0 < ε)
    (hc : ContinuousOn (lowFrequencyAmplitudeOriginZeroIntegrand p ell hell T X Y) (Icc 0 ε))
    (hB : ∀ ν ∈ Icc 0 ε, ‖lowFrequencyAmplitudeOriginZeroIntegrand p ell hell T X Y ν‖ ≤ C)
    (hb : 0 < b) (hbε : b ≤ ε) :
    Tendsto (fun a : ℝ => ∫ ν in a..b, lowFrequencyAmplitudeOriginIntegrand p ell hell T X Y ν)
      (𝓝[>] 0) (𝓝 (∫ ν in (0:ℝ)..b, lowFrequencyAmplitudeOriginIntegrand p ell hell T X Y ν)) := by
  have hz := low_frequency_amplitude_origin_upper_integral_zero p ell hell T X Y hε hB
  have ht := (tendsto_const_nhds (x:=(∫ ν in (0:ℝ)..b,
    lowFrequencyAmplitudeOriginIntegrand p ell hell T X Y ν))).sub hz
  simp only [sub_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds] with a ha hab
  have h0a := low_frequency_amplitude_origin_interval_integrable p ell hell T X Y hc
    (a:=0) le_rfl ha.le (hab.le.trans hbε)
  have habi := low_frequency_amplitude_origin_interval_integrable p ell hell T X Y hc ha.le hab.le hbε
  exact (eq_sub_iff_add_eq.mpr (by
    rw [add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals h0a habi)).symm

end RWZ
