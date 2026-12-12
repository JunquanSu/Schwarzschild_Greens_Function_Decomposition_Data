import RWZ.NIAHighFrequencyDelays
import RWZ.NIAHighFrequencyNonabsolute
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace RWZ.NIAHighFrequency
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology

noncomputable def channelPhase (p : Parity) (c : Channel) : ℝ :=
  match c with
  | .cross => 1
  | _ => RightJost.piaEndpointParityPhase p

theorem channel_phase_abs (p : Parity) (c : Channel) : |channelPhase p c|=1 := by
  cases c <;> simp [channelPhase,RightJost.pia_endpoint_parity_phase_abs]

theorem signed_coefficient_phase (p : Parity) (c : Channel) (θ : ℝ) :
    signedCoefficient p c θ=channelPhase p c*coefficient c θ := by
  cases c <;> simp [signedCoefficient,channelPhase]

noncomputable def delayedTerm (p : Parity) (c : Channel) (d ν : ℝ) : ℝ :=
  signedCoefficient p c (2*Real.pi*ν)*Real.exp (-d*ν)/ν

theorem signed_coefficient_continuous (p : Parity) (c : Channel) :
    Continuous (signedCoefficient p c) := by
  simpa only [funext (signed_coefficient_phase p c)] using
    continuous_const.mul (coefficient_continuous c)

theorem delayed_term_continuous (p : Parity) (c : Channel) (d : ℝ) :
    ContinuousOn (delayedTerm p c d) (Ioi 0) := by
  apply ContinuousOn.div ?_ continuousOn_id (fun ν hν => hν.ne')
  exact ((signed_coefficient_continuous p c).comp
    (continuous_const.mul continuous_id)).continuousOn.mul (by fun_prop)

theorem delayed_term_integrable (p : Parity) (c : Channel) {a d : ℝ}
    (ha : 0<a) (hd : 0<d) : IntegrableOn (delayedTerm p c d) (Ioi a) := by
  have hi := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hd) a).const_mul (1/(Real.pi*a))
  apply hi.mono' (((delayed_term_continuous p c d).mono
    (fun ν hν => ha.trans hν)).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ν hν
  have hνp : 0<ν := ha.trans hν
  rw [delayedTerm,Real.norm_eq_abs,abs_div,abs_mul,
    abs_of_pos (Real.exp_pos _),abs_of_pos hνp]
  calc
    _ ≤ (1/Real.pi)*Real.exp (-d*ν)/ν := by
      gcongr
      exact signed_coefficient_bound p c _
    _ ≤ (1/Real.pi)*Real.exp (-d*ν)/a :=
      div_le_div_of_nonneg_left (by positivity) ha hν.le
    _ = (1/(Real.pi*a))*Real.exp (-d*ν) := by ring

theorem delayed_term_improper (p : Parity) (c : Channel) {a d : ℝ}
    (ha : 0<a) (hd : 0≤d) :
    ∃ l : ℝ, Tendsto (fun B => ∫ ν in a..B,delayedTerm p c d ν) atTop (𝓝 l) := by
  rcases hd.eq_or_lt with hzero | hpos
  · obtain ⟨l,hl⟩ := coefficient_over_frequency_converges c ha
    refine ⟨channelPhase p c*l,?_⟩
    convert hl.const_mul (channelPhase p c) using 1
    funext B
    rw [←intervalIntegral.integral_const_mul]
    congr 1
    funext ν
    simp [delayedTerm,←hzero,signed_coefficient_phase]
    ring
  · exact ⟨_,intervalIntegral_tendsto_integral_Ioi a
      (delayed_term_integrable p c ha hpos) tendsto_id⟩

theorem undamped_term_not_integrable (p : Parity) (c : Channel) {a : ℝ} (ha : 0<a) :
    ¬ IntegrableOn (delayedTerm p c 0) (Ioi a) := by
  intro hi
  apply coefficient_over_frequency_not_integrable c ha
  apply (hi.const_mul (channelPhase p c)).congr
  filter_upwards [] with ν
  have hs : channelPhase p c*channelPhase p c=1 := by
    have hh := channel_phase_abs p c
    nlinarith [sq_abs (channelPhase p c)]
  simp only [delayedTerm,signed_coefficient_phase,neg_zero,zero_mul,Real.exp_zero,mul_one,
    frequencyCoefficient]
  rw [mul_div_assoc,←mul_assoc,hs,one_mul]

theorem leading_density_delayed_terms (p : Parity) {ν : ℝ} (hν : ν ≠ 0) (X Y T : ℝ) :
    leadingDensity p ν X Y T=delayedTerm p .right (T-X-Y) ν+
      delayedTerm p .cross (T-X+Y) ν+delayedTerm p .cross (T+X-Y) ν+
      delayedTerm p .left (T+X+Y) ν := by
  rw [leading_density_four_delays p hν]
  unfold delayedTerm
  simp only [neg_mul]
  ring_nf

theorem leading_density_strict_integrable (p : Parity) {a X Y T : ℝ}
    (ha : 0<a) (hT : spatialBudget X Y<T) :
    IntegrableOn (fun ν => leadingDensity p ν X Y T) (Ioi a) := by
  rcases four_delays_le_budget X Y with ⟨h1,h2,h3,h4⟩
  have hi1 := delayed_term_integrable p .right ha (show 0<T-X-Y by linarith)
  have hi2 := delayed_term_integrable p .cross ha (show 0<T-X+Y by linarith)
  have hi3 := delayed_term_integrable p .cross ha (show 0<T+X-Y by linarith)
  have hi4 := delayed_term_integrable p .left ha (show 0<T+X+Y by linarith)
  apply (((hi1.add hi2).add hi3).add hi4).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ν hν
  exact (leading_density_delayed_terms p (ha.trans hν).ne' X Y T).symm

end RWZ.NIAHighFrequency
