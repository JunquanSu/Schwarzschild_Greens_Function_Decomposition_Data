import RWZ.NIAHighFrequencyRW

namespace RWZ.NIAHighFrequency
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology

noncomputable def earlierLeft : ℝ := 1/16
noncomputable def earlierRight : ℝ := 1/8
def profilePhase (c : Channel) : ℝ := match c with | .cross => -1 | _ => 1
noncomputable def positiveProfile (c : Channel) (ν : ℝ) : ℝ :=
  profilePhase c*frequencyCoefficient c ν

theorem profile_phase_square (c : Channel) : profilePhase c*profilePhase c=1 := by
  cases c <;> norm_num [profilePhase]

theorem profile_phase_abs (c : Channel) : |profilePhase c|=1 := by
  cases c <;> norm_num [profilePhase]

theorem positive_profile_quarter (c : Channel) {ν : ℝ} (hν : ν∈Ioo 0 (1/4:ℝ)) :
    0<positiveProfile c ν := by
  have hθ : 0<2*Real.pi*ν := mul_pos (by positivity) hν.1
  have hθp : 2*Real.pi*ν<Real.pi/2 := by nlinarith [Real.pi_pos,hν.2]
  have hs : 0<Real.sin (2*Real.pi*ν) := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hc : 0<Real.cos (2*Real.pi*ν) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hθp⟩
  have hd : 0<Real.pi*modelDenominator (2*Real.pi*ν) := mul_pos Real.pi_pos (model_denominator_positive _)
  cases c with
  | right => simpa [positiveProfile,profilePhase,frequencyCoefficient,coefficient,numerator] using div_pos hc hd
  | cross =>
    change 0< -1*(-Real.sin (2*Real.pi*ν)*Real.cos (2*Real.pi*ν)/(Real.pi*modelDenominator (2*Real.pi*ν)))
    rw [show -1*(-Real.sin (2*Real.pi*ν)*Real.cos (2*Real.pi*ν)/(Real.pi*modelDenominator (2*Real.pi*ν)))=
      Real.sin (2*Real.pi*ν)*Real.cos (2*Real.pi*ν)/(Real.pi*modelDenominator (2*Real.pi*ν)) by ring]
    exact div_pos (mul_pos hs hc) hd
  | left => simpa [positiveProfile,profilePhase,frequencyCoefficient,coefficient,numerator] using
      div_pos (mul_pos (pow_pos hs 2) hc) hd

theorem positive_profile_continuous (c : Channel) : Continuous (positiveProfile c) :=
  continuous_const.mul (frequency_coefficient_continuous c)

noncomputable def positiveWindowMoment (c : Channel) (d : ℝ) : ℝ :=
  ∫ x in earlierLeft..earlierRight,Real.exp (d*x)*positiveProfile c x

theorem positive_window_moment (c : Channel) (d : ℝ) : 0<positiveWindowMoment c d := by
  have hc : Continuous (fun x => Real.exp (d*x)*positiveProfile c x) :=
    (by fun_prop : Continuous (fun x : ℝ => Real.exp (d*x))).mul (positive_profile_continuous c)
  apply intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _)
  · intro x hx
    have hxx : x∈Ioo (0:ℝ) (1/4) := by
      dsimp [earlierLeft,earlierRight] at hx
      constructor <;> linarith [hx.1,hx.2]
    exact mul_pos (Real.exp_pos _) (positive_profile_quarter c hxx)
  · norm_num [earlierLeft,earlierRight]

noncomputable def earlierMoment (p : Parity) (c : Channel) (d : ℝ) : ℝ :=
  ∫ x in earlierLeft..earlierRight,Real.exp (d*x)*signedCoefficient p c (2*Real.pi*x)

theorem earlier_moment_dictionary (p : Parity) (c : Channel) (d : ℝ) :
    earlierMoment p c d=channelPhase p c*profilePhase c*positiveWindowMoment c d := by
  unfold earlierMoment positiveWindowMoment
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [signed_coefficient_phase]
  unfold positiveProfile frequencyCoefficient
  linear_combination -(Real.exp (d*x)*channelPhase p c*coefficient c (2*Real.pi*x))*profile_phase_square c

/-- Every dominant channel has a NONZERO exponentially weighted moment
on this fixed subwindow. No ordinary-integral failure is inferred from a
pointwise sequence; the subsequent consumer uses these actual integrals. -/
theorem earlier_moment_nonzero (p : Parity) (c : Channel) (d : ℝ) : earlierMoment p c d≠0 := by
  rw [earlier_moment_dictionary]
  exact mul_ne_zero (mul_ne_zero (abs_pos.mp (by rw [channel_phase_abs];norm_num))
    (abs_pos.mp (by rw [profile_phase_abs];norm_num))) (positive_window_moment c d).ne'

end RWZ.NIAHighFrequency
