import RWZ.LowFrequencyAmplitudeBankPIAContinuity

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

/-- Both actual split densities are genuine Bochner integrands on each
finite positive COMMON frequency cutoff; their literal integral sum is zero.
No individual improper integral at the origin is used. -/
theorem low_frequency_amplitude_actual_PIA_common_cutoff (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    IntervalIntegrable (fun ν => lowFrequencyAmplitudeOriginPIADensity p ell ν T X Y) volume a b ∧
    IntervalIntegrable (fun ν => lowFrequencyAmplitudeOriginPIAReflectedDensity p ell hell ν T X Y) volume a b ∧
    (∫ ν in a..b, lowFrequencyAmplitudeOriginPIADensity p ell ν T X Y)+
      (∫ ν in a..b, lowFrequencyAmplitudeOriginPIAReflectedDensity p ell hell ν T X Y)=0 := by
  have hsub : Icc a b ⊆ Ioi (0:ℝ) := fun ν hν => ha.trans_le hν.1
  have hd : IntervalIntegrable (fun ν => lowFrequencyAmplitudeOriginPIADensity p ell ν T X Y) volume a b :=
    ((low_frequency_amplitude_actual_PIA_direct_continuous p ell hell T X Y).mono hsub).intervalIntegrable_of_Icc hab
  have hr : IntervalIntegrable (fun ν => lowFrequencyAmplitudeOriginPIAReflectedDensity p ell hell ν T X Y) volume a b :=
    ((low_frequency_amplitude_actual_PIA_reflected_continuous p ell hell T X Y).mono hsub).intervalIntegrable_of_Icc hab
  refine ⟨hd,hr,?_⟩
  rw [←intervalIntegral.integral_add hd hr]
  calc
    _ = ∫ _ν in a..b, (0:ℂ) := by
      apply intervalIntegral.integral_congr_ae
      apply Eventually.of_forall
      intro ν hν
      rw [uIoc_of_le hab] at hν
      rw [low_frequency_amplitude_actual_PIA_reflected_jump p ell hell (ha.trans hν.1) T X Y]
      exact add_neg_cancel _
    _ = 0 := by simp

/-- The origin limit is taken only AFTER exact cancellation at the
same finite cutoff. It does not assert two separate component limits. -/
theorem low_frequency_amplitude_actual_PIA_common_origin (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) {b : ℝ} (hb : 0<b) :
    Tendsto (fun a : ℝ =>
      (∫ ν in a..b, lowFrequencyAmplitudeOriginPIADensity p ell ν T X Y)+
      (∫ ν in a..b, lowFrequencyAmplitudeOriginPIAReflectedDensity p ell hell ν T X Y))
      (𝓝[>] 0) (𝓝 (0:ℂ)) := by
  apply (tendsto_const_nhds : Tendsto (fun _a : ℝ => (0:ℂ)) (𝓝[>] 0) (𝓝 0)).congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds] with a ha hab
  exact (low_frequency_amplitude_actual_PIA_common_cutoff p ell hell T X Y ha hab.le).2.2.symm

end RWZ
