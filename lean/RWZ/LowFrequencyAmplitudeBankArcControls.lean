import RWZ.LowFrequencyAmplitudeBankArc

namespace RWZ
open Set Filter
open scoped Topology

theorem low_frequency_amplitude_origin_arc_known_RW (T X Y : ℝ) :
    Tendsto (lowFrequencyAmplitudeFullOriginUpperArc .axial 2 (by norm_num) T X Y) (𝓝[>] 0) (𝓝 0) :=
  (low_frequency_amplitude_actual_full_origin_arcs .axial 2 (by norm_num) T X Y).2.1

theorem low_frequency_amplitude_origin_arc_known_Z (T X Y : ℝ) :
    Tendsto (lowFrequencyAmplitudeFullOriginLowerArc .polar 3 (by norm_num) T X Y) (𝓝[>] 0) (𝓝 0) :=
  (low_frequency_amplitude_actual_full_origin_arcs .polar 3 (by norm_num) T X Y).2.2.1

end RWZ
