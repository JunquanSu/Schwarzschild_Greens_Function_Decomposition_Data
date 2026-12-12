import RWZ.LowFrequencyAmplitudeBankSplitContinuity

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

noncomputable def lowFrequencyAmplitudeOriginRightDirectArc (p : Parity) (ell : ℕ)
    (σ T X Y a b r : ℝ) : ℂ :=
  ∫ θ in a..b, lowFrequencyAmplitudeOriginRightDirectDensity p ell σ T X Y r θ

noncomputable def lowFrequencyAmplitudeOriginRightReflectedArc (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ T X Y a b r : ℝ) : ℂ :=
  ∫ θ in a..b, lowFrequencyAmplitudeOriginRightReflectedDensity p ell hell σ T X Y r θ

/-- Actual correlated finite-detour prescription: first combine the
two literal genuinely integrable terms at the SAME radius; only their
sum is then sent to radius zero. No separate component limit is assumed. -/
theorem low_frequency_amplitude_origin_actual_common_subdetour (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y a b : ℝ)
    (ha : 0≤a) (hab : a≤b) (hb : b≤Real.pi) :
    (∃ ε : ℝ, 0<ε ∧ ε<(1/4:ℝ) ∧ ∀ r : ℝ, 0<r → r≤ε →
      IntervalIntegrable (lowFrequencyAmplitudeOriginRightDirectDensity p ell σ T X Y r) volume a b ∧
      IntervalIntegrable (lowFrequencyAmplitudeOriginRightReflectedDensity p ell hell σ T X Y r) volume a b ∧
      lowFrequencyAmplitudeBankArcIntegral p ell hell σ T X Y a b r=
        lowFrequencyAmplitudeOriginRightDirectArc p ell σ T X Y a b r+
          lowFrequencyAmplitudeOriginRightReflectedArc p ell hell σ T X Y a b r) ∧
    Tendsto (fun r => lowFrequencyAmplitudeOriginRightDirectArc p ell σ T X Y a b r+
      lowFrequencyAmplitudeOriginRightReflectedArc p ell hell σ T X Y a b r) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ε,hε,hεq,hcontrol⟩ := low_frequency_amplitude_origin_actual_finite_split_density p ell hell hσ T X Y
  have hfinite (r : ℝ) (hr : 0<r) (hrε : r≤ε) :
      IntervalIntegrable (lowFrequencyAmplitudeOriginRightDirectDensity p ell σ T X Y r) volume a b ∧
      IntervalIntegrable (lowFrequencyAmplitudeOriginRightReflectedDensity p ell hell σ T X Y r) volume a b ∧
      lowFrequencyAmplitudeBankArcIntegral p ell hell σ T X Y a b r=
        lowFrequencyAmplitudeOriginRightDirectArc p ell σ T X Y a b r+
          lowFrequencyAmplitudeOriginRightReflectedArc p ell hell σ T X Y a b r := by
    have hc := hcontrol r hr hrε
    have hsub : Icc a b ⊆ Icc 0 Real.pi := fun _ hθ => ⟨ha.trans hθ.1,hθ.2.trans hb⟩
    have hd : IntervalIntegrable (lowFrequencyAmplitudeOriginRightDirectDensity p ell σ T X Y r) volume a b :=
      (hc.1.mono hsub).intervalIntegrable_of_Icc hab
    have hr : IntervalIntegrable (lowFrequencyAmplitudeOriginRightReflectedDensity p ell hell σ T X Y r) volume a b :=
      (hc.2.1.mono hsub).intervalIntegrable_of_Icc hab
    refine ⟨hd,hr,?_⟩
    dsimp [lowFrequencyAmplitudeBankArcIntegral,lowFrequencyAmplitudeOriginRightDirectArc,
      lowFrequencyAmplitudeOriginRightReflectedArc]
    rw [←intervalIntegral.integral_add hd hr]
    apply intervalIntegral.integral_congr_ae
    apply Eventually.of_forall
    intro θ hθ
    rw [uIoc_of_le hab] at hθ
    exact hc.2.2 θ (hsub ⟨hθ.1.le,hθ.2⟩)
  refine ⟨⟨ε,hε,hεq,hfinite⟩,?_⟩
  apply (low_frequency_amplitude_bank_actual_origin_subarc p ell hell hσ T X Y a b ha hab hb).2.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds] with r hr hrε
  exact (hfinite r hr hrε.le).2.2

theorem low_frequency_amplitude_actual_right_split_origin (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) :
    (∃ ε : ℝ, 0<ε ∧ ε<(1/4:ℝ) ∧ ∀ r : ℝ, 0<r → r≤ε →
      IntervalIntegrable (lowFrequencyAmplitudeOriginRightDirectDensity p ell σ T X Y r) volume 0 Real.pi ∧
      IntervalIntegrable (lowFrequencyAmplitudeOriginRightReflectedDensity p ell hell σ T X Y r) volume 0 Real.pi ∧
      lowFrequencyAmplitudeBankArcIntegral p ell hell σ T X Y 0 Real.pi r=
        lowFrequencyAmplitudeOriginRightDirectArc p ell σ T X Y 0 Real.pi r+
          lowFrequencyAmplitudeOriginRightReflectedArc p ell hell σ T X Y 0 Real.pi r) ∧
    Tendsto (fun r => lowFrequencyAmplitudeOriginRightDirectArc p ell σ T X Y 0 Real.pi r+
      lowFrequencyAmplitudeOriginRightReflectedArc p ell hell σ T X Y 0 Real.pi r) (𝓝[>] 0) (𝓝 0) :=
  low_frequency_amplitude_origin_actual_common_subdetour p ell hell hσ T X Y 0 Real.pi
    le_rfl Real.pi_pos.le le_rfl

end RWZ
