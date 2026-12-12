import RWZ.LowFrequencyAmplitudeVertical

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

/-- The constant spherical reference is an exact planted instrument control;
ell=0 here is not the physical ell>=2 amplitude theorem. -/
theorem low_frequency_amplitude_vertical_planted_reference (A σ t : ℝ) :
    lowFrequencyAmplitudeVerticalM 0 0 A σ t = 1 := by
  simp [lowFrequencyAmplitudeVerticalM,lowFrequencyAmplitudeSheetReference,
    lowFrequencyAmplitudeEnvelope,low_frequency_amplitude_complex_zero,lowFrequencyActualUPConstant]

theorem low_frequency_amplitude_vertical_planted_kernel :
    lowFrequencyAmplitudeVerticalKernel 0 0 1 1 2 5 = (3:ℂ) := by
  norm_num [lowFrequencyAmplitudeVerticalKernel,lowFrequencyAmplitudeVerticalM,
    lowFrequencyAmplitudeSheetReference,lowFrequencyAmplitudeEnvelope,
    low_frequency_amplitude_complex_zero,lowFrequencyActualUPConstant]

theorem low_frequency_amplitude_vertical_planted_path_kernel :
    (speed 1)^2*lowFrequencyAmplitudeVerticalKernel 0 0 1 1 2 5 = (-3:ℂ) := by
  rw [low_frequency_amplitude_vertical_planted_kernel]
  norm_num [speed]

theorem low_frequency_amplitude_vertical_wrong_path_sign_rejected :
    (speed 1)^2*lowFrequencyAmplitudeVerticalKernel 0 0 1 1 2 5 ≠ (3:ℂ) := by
  rw [low_frequency_amplitude_vertical_planted_path_kernel]
  norm_num

theorem low_frequency_amplitude_vertical_wrong_tangent_rejected : speed (-1) ≠ Complex.I := by
  intro h
  have hi := congrArg Complex.im h
  norm_num [speed] at hi

end RWZ
