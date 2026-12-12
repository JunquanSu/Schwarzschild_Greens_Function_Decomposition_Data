import RWZ.LowFrequencyBranchFirstResponseInverse

namespace RWZ.LowFrequencyBranchFirst.Response
open Set Filter
open scoped Topology

theorem frequency_log_real_small :
    Tendsto (fun ν : ℝ => ν*Real.log ν) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Real.rpow_one,mul_comm] using
    (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ)<1))

theorem frequency_log_square_real_small :
    Tendsto (fun ν : ℝ => ν*(Real.log ν)^2) (𝓝[>] 0) (𝓝 0) := by
  have h := (SpatialForcing.log_square_over_radius_limit 0).comp tendsto_inv_nhdsGT_zero
  simpa only [Function.comp_def,add_zero,Real.log_inv,neg_sq,div_inv_eq_mul,mul_comm] using h

theorem frequency_log_complex_small :
    Tendsto (fun ν : ℝ => (ν:ℂ)*(Real.log ν:ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp frequency_log_real_small
  simpa only [Function.comp_def,Complex.ofReal_zero,Complex.ofReal_mul] using h

theorem frequency_log_square_complex_small :
    Tendsto (fun ν : ℝ => (ν:ℂ)*(Real.log ν:ℂ)^2) (𝓝[>] 0) (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp frequency_log_square_real_small
  simpa only [Function.comp_def,Complex.ofReal_zero,Complex.ofReal_mul,Complex.ofReal_pow] using h

theorem frequency_complex_small : Tendsto (fun ν : ℝ => (ν:ℂ)) (𝓝[>] 0) (𝓝 0) :=
  Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

theorem actual_log_factor_small (σ : ℝ) :
    Tendsto (fun ν : ℝ => (-(ν:ℂ))*lowFrequencyAmplitudeActualNIALogPhase ν σ)
      (𝓝[>] 0) (𝓝 0) := by
  let phase := Complex.I*(σ:ℂ)*(Real.pi:ℂ)
  have h := frequency_log_complex_small.neg.add (frequency_complex_small.mul_const phase)
  simp only [neg_zero,zero_mul,add_zero] at h
  convert h using 1
  funext ν
  dsimp [lowFrequencyAmplitudeActualNIALogPhase,phase]
  ring

theorem actual_log_square_factor_small (σ : ℝ) :
    Tendsto (fun ν : ℝ => (-(ν:ℂ))*(lowFrequencyAmplitudeActualNIALogPhase ν σ)^2)
      (𝓝[>] 0) (𝓝 0) := by
  let phase := Complex.I*(σ:ℂ)*(Real.pi:ℂ)
  have h := (frequency_log_square_complex_small.neg.add
    (frequency_log_complex_small.mul_const (2*phase))).sub (frequency_complex_small.mul_const (phase^2))
  simp only [neg_zero,zero_mul,add_zero,sub_zero] at h
  convert h using 1
  funext ν
  dsimp [lowFrequencyAmplitudeActualNIALogPhase,phase]
  ring

theorem actual_log_denominator_limit (σ : ℝ) :
    Tendsto (fun ν : ℝ => 1-(-(ν:ℂ))*lowFrequencyAmplitudeActualNIALogPhase ν σ)
      (𝓝[>] 0) (𝓝 1) := by
  simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℂ))).sub (actual_log_factor_small σ)

theorem actual_log_denominator_eventually_nonzero (σ : ℝ) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0,1-(-(ν:ℂ))*lowFrequencyAmplitudeActualNIALogPhase ν σ≠0 :=
  (actual_log_denominator_limit σ).eventually (eventually_ne_nhds (by norm_num : (1:ℂ)≠0))

end RWZ.LowFrequencyBranchFirst.Response
