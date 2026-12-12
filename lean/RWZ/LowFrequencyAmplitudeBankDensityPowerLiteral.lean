import RWZ.LowFrequencyAmplitudeBankDensityPowerLimits
import RWZ.LowFrequencyAmplitudeBankPIA

namespace RWZ
open Set Filter
open scoped Topology

theorem low_frequency_amplitude_actual_PIA_signed_origin_power_limit (p : Parity) (ell : ℕ)
    (hell : 2≤ell) (T X Y : ℝ) :
    Tendsto (fun ν : ℝ => ν^(2*ell)*
      ((-1:ℂ)^ell*lowFrequencyAmplitudeOriginPIADensity p ell ν T X Y).re)
      (𝓝[>] 0) (𝓝 (lowFrequencyAmplitudePIAOriginMagnitude p ell X Y)) := by
  have h := (low_frequency_amplitude_actual_PIA_origin_power_limit p ell hell T X Y).const_mul ((-1:ℂ)^ell)
  rw [low_frequency_amplitude_PIA_origin_coefficient_signed] at h
  have hr := (Complex.continuous_re.tendsto (lowFrequencyAmplitudePIAOriginMagnitude p ell X Y:ℂ)).comp h
  simp only [Complex.ofReal_re] at hr
  apply hr.congr'
  exact Eventually.of_forall (fun ν => by
    change (((-1:ℂ)^ell*((ν:ℂ)^(2*ell)*
      lowFrequencyAmplitudeOriginPIADensity p ell ν T X Y)).re)=_
    rw [mul_left_comm ((-1:ℂ)^ell) ((ν:ℂ)^(2*ell))]
    rw [←Complex.ofReal_pow]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero])

theorem low_frequency_amplitude_actual_PIA_reflected_origin_power_limit (p : Parity) (ell : ℕ)
    (hell : 2≤ell) (T X Y : ℝ) :
    Tendsto (fun ν : ℝ => (ν:ℂ)^(2*ell)*lowFrequencyAmplitudeOriginPIAReflectedDensity p ell hell ν T X Y)
      (𝓝[>] 0) (𝓝 (-lowFrequencyAmplitudePIAOriginCoefficient p ell X Y)) := by
  apply (low_frequency_amplitude_actual_PIA_origin_power_limit p ell hell T X Y).neg.congr'
  filter_upwards [self_mem_nhdsWithin] with ν hν
  rw [low_frequency_amplitude_actual_PIA_reflected_jump p ell hell hν T X Y]
  ring

/-- Literal full NIA Green jump, before density normalization. -/
theorem low_frequency_amplitude_actual_NIA_full_jump_origin_power_limit (p : Parity) (ell : ℕ)
    (hell : 2≤ell) (X Y : ℝ) :
    Tendsto (fun ν : ℝ => niaGreenJump p ell hell ν X Y/(ν:ℂ)^(2*ell+2))
      (𝓝[>] 0) (𝓝 ((2*(Real.pi:ℂ)*Complex.I)*lowFrequencyAmplitudeNIAOriginCoefficient p ell X Y)) := by
  have h := (low_frequency_amplitude_actual_NIA_origin_power_limit p ell hell 0 X Y).const_mul
    (2*(Real.pi:ℂ)*Complex.I)
  apply h.congr'
  exact Eventually.of_forall (fun ν => by
    dsimp only [lowFrequencyAmplitudeOriginNIADensity]
    simp only [Complex.ofReal_zero,mul_zero,neg_zero,Complex.exp_zero,one_mul]
    have hc : 2*(Real.pi:ℂ)*Complex.I≠0 := mul_ne_zero
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    rw [←mul_div_assoc,←mul_div_assoc,mul_div_cancel_left₀ _ hc])

end RWZ
