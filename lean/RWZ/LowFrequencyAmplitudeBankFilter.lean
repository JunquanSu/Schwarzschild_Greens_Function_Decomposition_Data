import RWZ.LowFrequencyAmplitudeBankWindow

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

/-- Whole closed compatible bank, with only its zero frequency removed. -/
noncomputable abbrev lowFrequencyAmplitudeBankFilter (σ : ℝ) : Filter ℂ :=
  𝓝[{s : ℂ | s≠0 ∧ 0≤(damping s σ).re}] 0

theorem low_frequency_amplitude_bank_frequency_zero (σ : ℝ) :
    Tendsto (fun s : ℂ => s) (lowFrequencyAmplitudeBankFilter σ) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem low_frequency_amplitude_bank_norm_zero (σ : ℝ) :
    Tendsto (fun s : ℂ => ‖s‖) (lowFrequencyAmplitudeBankFilter σ) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa only [norm_zero] using (low_frequency_amplitude_bank_frequency_zero σ).norm
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact norm_pos_iff.mpr hs.1

theorem low_frequency_amplitude_bank_eventually {P : ℂ → Prop}
    (hP : LowFrequencyAmplitudeBankEventually P) (σ : ℝ) :
    ∀ᶠ s : ℂ in lowFrequencyAmplitudeBankFilter σ, P s := by
  filter_upwards [(low_frequency_amplitude_bank_norm_zero σ).eventually hP] with s hs
  exact hs s rfl

/-- The closed-bank filter is genuinely approached by negative real
frequencies. It is not an empty-domain limit. -/
theorem low_frequency_amplitude_bank_negative_path (σ : ℝ) :
    Tendsto (fun ν : ℝ => -(ν:ℂ)) (𝓝[>] 0) (lowFrequencyAmplitudeBankFilter σ) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa only [Complex.ofReal_zero,neg_zero] using
      (Complex.continuous_ofReal.neg.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ν hν
    exact ⟨neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν.ne'),by simp [damping,speed,Complex.mul_re]⟩

theorem low_frequency_amplitude_bank_neBot (σ : ℝ) :
    (lowFrequencyAmplitudeBankFilter σ).NeBot :=
  (low_frequency_amplitude_bank_negative_path σ).neBot

end RWZ
