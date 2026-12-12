import RWZ.NIAHighFrequencyEarlierCauchy

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology

theorem signed_frequency_nat_shift (p : Parity) (c : Channel) (N : ℕ) (x : ℝ) :
    signedCoefficient p c (2*Real.pi*((N:ℝ)+x))=signedCoefficient p c (2*Real.pi*x) := by
  have hp := ((frequency_coefficient_periodic c).nat_mul N) x
  simp only [mul_one] at hp
  rw [signed_coefficient_phase,signed_coefficient_phase]
  exact congrArg (fun u : ℝ => channelPhase p c*u) (by simpa only [frequencyCoefficient,add_comm] using hp)

theorem earlier_ratio_error {n x : ℝ} (hn : 0<n) (hx : x∈Icc (0:ℝ) 1) :
    |n/(n+x)-1|≤1/n := by
  have hnx : 0<n+x := add_pos_of_pos_of_nonneg hn hx.1
  rw [show n/(n+x)-1= -x/(n+x) by field_simp,
    abs_div,abs_neg,abs_of_nonneg hx.1,abs_of_pos hnx]
  exact (div_le_div_of_nonneg_right hx.2 hnx.le).trans
    (one_div_le_one_div_of_le hn (by linarith only [hx.1]))

theorem earlier_inverse_sqrt_ratio {n x : ℝ} (hn : 0<n) (hx : 0≤x) :
    n/((n+x)*Real.sqrt (n+x))≤1/Real.sqrt n := by
  have hnx : 0<n+x := add_pos_of_pos_of_nonneg hn hx
  have hsp : 0<Real.sqrt n := Real.sqrt_pos.mpr hn
  have hspx : 0<Real.sqrt (n+x) := Real.sqrt_pos.mpr hnx
  have hr : n/(n+x)≤1 := (div_le_one hnx).mpr (by linarith only [hx])
  calc
    _=(n/(n+x))*(1/Real.sqrt (n+x)) := by field_simp [hnx.ne',hspx.ne']
    _≤1*(1/Real.sqrt (n+x)) := mul_le_mul_of_nonneg_right hr (by positivity)
    _≤1/Real.sqrt n := by
      simp only [one_mul]
      exact one_div_le_one_div_of_le hsp (Real.sqrt_le_sqrt (by linarith only [hx]))

theorem earlier_model_scaled (p : Parity) (N : ℕ) (x X Y d : ℝ) :
    earlierScale d N*dominantTimeModel p ((N:ℝ)+x) X Y (spatialBudget X Y-d)=
      ((Real.exp (d*x)*signedCoefficient p (dominantChannel X Y) (2*Real.pi*x)*
        ((N:ℝ)/((N:ℝ)+x)):ℝ):ℂ) := by
  have he : Real.exp (-d*(N:ℝ))*Real.exp (-((N:ℝ)+x)*(spatialBudget X Y-d-spatialBudget X Y))=
      Real.exp (d*x) := by
    rw [←Real.exp_add]
    congr 1
    ring
  unfold earlierScale dominantTimeModel
  rw [signed_frequency_nat_shift]
  push_cast
  have hec := congrArg (fun r : ℝ => (r:ℂ)) he
  push_cast at hec
  rw [show ((N:ℂ)*Complex.exp (-(d:ℂ)*(N:ℂ)))*
      (Complex.exp (-((N:ℂ)+(x:ℂ))*((spatialBudget X Y:ℂ)-(d:ℂ)-(spatialBudget X Y:ℂ)))*
        ((signedCoefficient p (dominantChannel X Y) (2*Real.pi*x):ℂ)/((N:ℂ)+(x:ℂ))))=
      (Complex.exp (-(d:ℂ)*(N:ℂ))*Complex.exp (-((N:ℂ)+(x:ℂ))*
        ((spatialBudget X Y:ℂ)-(d:ℂ)-(spatialBudget X Y:ℂ))))*
        ((signedCoefficient p (dominantChannel X Y) (2*Real.pi*x):ℂ)*((N:ℂ)/((N:ℂ)+(x:ℂ)))) by ring,
    hec]
  ring

theorem earlier_model_scaled_error (p : Parity) (N : ℕ) {x d : ℝ} (X Y : ℝ)
    (hN : 0<(N:ℝ)) (hd : 0<d) (hx : x∈Icc (0:ℝ) 1) :
    ‖earlierScale d N*dominantTimeModel p ((N:ℝ)+x) X Y (spatialBudget X Y-d)-
      ((Real.exp (d*x)*signedCoefficient p (dominantChannel X Y) (2*Real.pi*x):ℝ):ℂ)‖≤
        Real.exp d/(Real.pi*(N:ℝ)) := by
  rw [earlier_model_scaled,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    show Real.exp (d*x)*signedCoefficient p (dominantChannel X Y) (2*Real.pi*x)*((N:ℝ)/((N:ℝ)+x))-
      Real.exp (d*x)*signedCoefficient p (dominantChannel X Y) (2*Real.pi*x)=
      Real.exp (d*x)*signedCoefficient p (dominantChannel X Y) (2*Real.pi*x)*((N:ℝ)/((N:ℝ)+x)-1) by ring,
    abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (d*x)≤Real.exp d := Real.exp_le_exp.mpr (by nlinarith only [hx.2,hd])
  calc
    _≤Real.exp d*(1/Real.pi)*(1/(N:ℝ)) := by
      gcongr
      · exact signed_coefficient_bound p _ _
      · exact earlier_ratio_error hN hx
    _=_ := by ring

end RWZ.NIAHighFrequency
