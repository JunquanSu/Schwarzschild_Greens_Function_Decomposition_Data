import RWZ.LowFrequencyAmplitudeOriginIntegralContinuous

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_origin_integral_eq_zero_extension (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ ν in a..b, lowFrequencyAmplitudeOriginIntegrand p ell hell T X Y ν)=
      ∫ ν in a..b, lowFrequencyAmplitudeOriginZeroIntegrand p ell hell T X Y ν := by
  apply intervalIntegral.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro ν hν
  rw [uIoc_of_le hab] at hν
  exact (low_frequency_amplitude_origin_zero_integrand_eq p ell hell T X Y
    (ne_of_gt (ha.trans_lt hν.1))).symm

theorem low_frequency_amplitude_origin_interval_integrable (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) {ε a b : ℝ}
    (hc : ContinuousOn (lowFrequencyAmplitudeOriginZeroIntegrand p ell hell T X Y) (Icc 0 ε))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ ε) :
    IntervalIntegrable (lowFrequencyAmplitudeOriginIntegrand p ell hell T X Y) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
  have hz : IntegrableOn (lowFrequencyAmplitudeOriginZeroIntegrand p ell hell T X Y) (Ioc a b) :=
    hc.integrableOn_Icc.mono_set (fun ν hν => ⟨ha.trans hν.1.le,hν.2.trans hb⟩)
  apply hz.congr_fun _ measurableSet_Ioc
  intro ν hν
  exact low_frequency_amplitude_origin_zero_integrand_eq p ell hell T X Y (ne_of_gt (ha.trans_lt hν.1))

theorem low_frequency_amplitude_origin_small_integral_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) {ε C b : ℝ}
    (hB : ∀ ν ∈ Icc 0 ε, ‖lowFrequencyAmplitudeOriginZeroIntegrand p ell hell T X Y ν‖ ≤ C)
    (hb : 0 ≤ b) (hbε : b ≤ ε) :
    ‖∫ ν in (0:ℝ)..b, lowFrequencyAmplitudeOriginIntegrand p ell hell T X Y ν‖ ≤ C*b := by
  rw [low_frequency_amplitude_origin_integral_eq_zero_extension p ell hell T X Y le_rfl hb]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=b)
    (f:=lowFrequencyAmplitudeOriginZeroIntegrand p ell hell T X Y) (C:=C) (by
      intro ν hν
      rw [uIoc_of_le hb] at hν
      exact hB ν ⟨hν.1.le,hν.2.trans hbε⟩)
  simpa only [sub_zero,abs_of_nonneg hb] using h

end RWZ
