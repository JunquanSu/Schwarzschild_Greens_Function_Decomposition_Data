import RWZ.LowFrequencyAmplitudeBankPIA

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_PIA_known_RW_negative_coordinates (T : ℝ) :
    (∫ ν in (1/7:ℝ)..(1/3:ℝ), lowFrequencyAmplitudeOriginPIADensity .axial 2 ν T (-3) (-1))+
      (∫ ν in (1/7:ℝ)..(1/3:ℝ), lowFrequencyAmplitudeOriginPIAReflectedDensity .axial 2
        (by norm_num) ν T (-3) (-1))=0 :=
  (low_frequency_amplitude_actual_PIA_common_cutoff .axial 2 (by norm_num) T (-3) (-1)
    (by norm_num : (0:ℝ)<1/7) (by norm_num : (1/7:ℝ)≤1/3)).2.2

theorem low_frequency_amplitude_PIA_known_Z_mixed_coordinates (T : ℝ) :
    Tendsto (fun a : ℝ =>
      (∫ ν in a..1, lowFrequencyAmplitudeOriginPIADensity .polar 2 ν T (-2) 1)+
      (∫ ν in a..1, lowFrequencyAmplitudeOriginPIAReflectedDensity .polar 2
        (by norm_num) ν T (-2) 1)) (𝓝[>] 0) (𝓝 (0:ℂ)) :=
  low_frequency_amplitude_actual_PIA_common_origin .polar 2 (by norm_num) T (-2) 1 (by norm_num)

end RWZ
