import RWZ.StaticHorizon

namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 1500000

theorem static_polar_gamma_positive {L : ℝ} (hL : 6 ≤ L) : 0 < darbouxGamma L := by
  unfold darbouxGamma
  exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)

theorem static_polar_gamma_ne_zero {L : ℝ} (hL : 6 ≤ L) : (darbouxGamma L:ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (static_polar_gamma_positive hL))

/-- Ordinary Darboux transform at exactly zero frequency. No normalized
nonzero-frequency derivative expression is evaluated at s=0. -/
noncomputable def staticPolarWave (L x : ℝ) : ℂ :=
  darbouxWave (physicalDarbouxU L) (canonicalHorizon (physicalRWExpansion L) 0) x/(darbouxGamma L:ℂ)

noncomputable def staticPolarWaveState (L x : ℝ) : ℂ :=
  (((physicalRW L x:ℂ)+deriv (physicalDarbouxU L) x)*canonicalHorizon (physicalRWExpansion L) 0 x+
    physicalDarbouxU L x*deriv (canonicalHorizon (physicalRWExpansion L) 0) x)/(darbouxGamma L:ℂ)

theorem static_polar_rw_derivative (L x : ℝ) :
    HasDerivAt (canonicalHorizon (physicalRWExpansion L) 0)
      (deriv (canonicalHorizon (physicalRWExpansion L) 0) x) x :=
  (continued_horizon_derivative (physicalRWExpansion L).continuous (physicalRWExpansion L).w
    (horizonExpansionAnchor (physicalRWExpansion L)) 0 x).differentiableAt.hasDerivAt

theorem static_polar_rw_ode (L x : ℝ) :
    HasDerivAt (deriv (canonicalHorizon (physicalRWExpansion L) 0))
      ((physicalRW L x:ℂ)*canonicalHorizon (physicalRWExpansion L) 0 x) x := by
  simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] using
    canonical_horizon_ode (physicalRWExpansion L) 0 x

theorem static_polar_wave_derivative {L : ℝ} (hL : 6 ≤ L) (x : ℝ) :
    HasDerivAt (staticPolarWave L) (staticPolarWaveState L x) x := by
  have hU := (physical_darboux_complex_derivative hL x).differentiableAt.hasDerivAt
  have h := ((static_polar_rw_ode L x).add (hU.mul (static_polar_rw_derivative L x))).div_const (darbouxGamma L:ℂ)
  convert h using 1
  unfold staticPolarWaveState
  ring

theorem static_polar_wave_ode {L : ℝ} (hL : 6 ≤ L) (x : ℝ) :
    HasDerivAt (deriv (staticPolarWave L)) ((physicalZerilli ((L-2)/2) x:ℂ)*staticPolarWave L x) x := by
  let f := canonicalHorizon (physicalRWExpansion L) 0
  have hd (y : ℝ) : HasDerivAt (darbouxWave (physicalDarbouxU L) f)
      (deriv (darbouxWave (physicalDarbouxU L) f) y) y := by
    have h := (static_polar_rw_ode L y).add
      (((physical_darboux_complex_derivative hL y).differentiableAt.hasDerivAt).mul (static_polar_rw_derivative L y))
    exact h.differentiableAt.hasDerivAt
  have he : deriv (staticPolarWave L) = fun y => deriv (darbouxWave (physicalDarbouxU L) f) y/(darbouxGamma L:ℂ) :=
    funext (fun y => ((hd y).div_const (darbouxGamma L:ℂ)).deriv)
  rw [he]
  have h := (physical_darboux_wave_equation hL 0 f (static_polar_rw_derivative L)
    (fun y => by simpa using static_polar_rw_ode L y) x).div_const (darbouxGamma L:ℂ)
  convert h using 1
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
  unfold staticPolarWave
  ring

theorem static_polar_rw_potential_limit (L : ℝ) :
    Tendsto (fun x => (physicalRW L x:ℂ)) atBot (𝓝 0) := by
  have hc : ContinuousAt (rwPotential L) 1 := by unfold rwPotential; fun_prop
  have h := (Complex.continuous_ofReal.tendsto 0).comp
    (show Tendsto (physicalRW L) atBot (𝓝 0) from by
      simpa [physicalRW,rwPotential] using hc.tendsto.comp exterior_z_horizon_limit)
  exact h

theorem static_polar_u_derivative_limit {L : ℝ} (hL : 6 ≤ L) :
    Tendsto (deriv (physicalDarbouxU L)) atBot (𝓝 0) := by
  have hU := (physical_darboux_complex_endpoint_limits hL).1
  have h := ((hU.pow 2).sub_const ((darbouxGamma L:ℂ)^2)).sub (static_polar_rw_potential_limit L)
  simp only [sub_self,sub_zero] at h
  apply h.congr'
  filter_upwards [] with x
  change physicalDarbouxU L x^2-(darbouxGamma L:ℂ)^2-(physicalRW L x:ℂ) = deriv (physicalDarbouxU L) x
  linear_combination -(physical_darboux_complex_factorization hL x).1

/-- Actual ordinary zero-frequency value and derivative limits. The second
row uses RW potential/U' limits and the RW zero-state limits, not division by s. -/
theorem static_polar_wave_unit_state {L : ℝ} (hL : 6 ≤ L) :
    Tendsto (staticPolarWave L) atBot (𝓝 1) ∧ Tendsto (deriv (staticPolarWave L)) atBot (𝓝 0) := by
  have hf := static_horizon_canonical_zero_unit_state (physicalRWExpansion L)
  have hU := (physical_darboux_complex_endpoint_limits hL).1
  constructor
  · have h := (hf.2.add (hU.mul hf.1)).div_const (darbouxGamma L:ℂ)
    simpa only [staticPolarWave,darbouxWave,mul_one,zero_add,div_self (static_polar_gamma_ne_zero hL)] using h
  · have h := (((static_polar_rw_potential_limit L).add (static_polar_u_derivative_limit hL)).mul hf.1 |>.add
      (hU.mul hf.2)).div_const (darbouxGamma L:ℂ)
    simp only [zero_add,zero_mul,mul_zero,add_zero,zero_div] at h
    apply h.congr'
    exact Eventually.of_forall (fun x => (static_polar_wave_derivative hL x).deriv.symm)

end RWZ
