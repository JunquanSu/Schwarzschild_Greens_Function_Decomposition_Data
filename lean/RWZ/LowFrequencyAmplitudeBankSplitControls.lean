import RWZ.LowFrequencyAmplitudeBankSplit

namespace RWZ
open Set Filter
open scoped Topology

theorem low_frequency_amplitude_split_known_RW (T : ℝ) :
    Tendsto (fun r => lowFrequencyAmplitudeOriginRightDirectArc .axial 2 1 T (-1) 2 0 Real.pi r+
      lowFrequencyAmplitudeOriginRightReflectedArc .axial 2 (by norm_num) 1 T (-1) 2 0 Real.pi r) (𝓝[>] 0) (𝓝 0) :=
  (low_frequency_amplitude_actual_right_split_origin .axial 2 (by norm_num) (Or.inl rfl) T (-1) 2).2

theorem low_frequency_amplitude_split_known_Z (_T : ℝ) :
    ∀ᶠ s : ℂ in lowFrequencyAmplitudeBankFilter (-1), ContinuedUP.green .polar 3 (by norm_num) (-1) s 0 (-2)=
      lowFrequencyAmplitudeOriginRightDirect .polar 3 (-1) s 0 (-2)+
        lowFrequencyAmplitudeOriginRightReflected .polar 3 (by norm_num) (-1) s 0 (-2) :=
  low_frequency_amplitude_bank_actual_right_split .polar 3 (by norm_num) (Or.inr rfl) 0 (-2)

end RWZ
