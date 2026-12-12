import RWZ.PhysicalFrobeniusPropagation

namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 1000000

theorem static_horizon_patch_zero_unit_state (d : PhysicalHorizonExpansion) :
    Tendsto (fun X : ℝ => physicalFrobeniusHorizon d.w 0 X) atBot (𝓝 1) ∧
    Tendsto (fun X : ℝ => physicalFrobeniusHorizonState d.w 0 X) atBot (𝓝 0) := by
  constructor
  · simpa only [zero_mul,Complex.exp_zero,div_one] using
      physical_frobenius_horizon_unit d.w 0 d.C_pos d.R_pos d.bound
  · have hq : Tendsto (fun X : ℝ => -Complex.exp (X:ℂ)) atBot (𝓝 0) := by
      simpa only [Function.comp_apply,Complex.ofReal_exp,Complex.ofReal_zero,neg_zero] using
        (Complex.continuous_ofReal.tendsto 0 |>.comp Real.tendsto_exp_atBot).neg
    have h := (physical_frobenius_euler_differentiable d.w 0 d.C_pos d.R_pos d.bound 1
      (z := 0) (by simp)).continuousAt.tendsto.comp hq
    rw [(physical_frobenius_unit_state d.w 0).2] at h
    simpa only [physicalFrobeniusHorizonState,zero_mul,Complex.exp_zero,zero_add,one_mul] using h

/-- The actual canonical zero-frequency state, obtained from its actual
convergent Frobenius recurrence and fixed-anchor ODE continuation. -/
theorem static_horizon_canonical_zero_unit_state (d : PhysicalHorizonExpansion) :
    Tendsto (canonicalHorizon d 0) atBot (𝓝 1) ∧
    Tendsto (deriv (canonicalHorizon d 0)) atBot (𝓝 0) := by
  have hn : ∀ m : ℕ, 0 < m → (m:ℂ)+2*0 ≠ 0 := by
    intro m hm
    simpa using (Nat.cast_ne_zero.mpr hm.ne' : (m:ℂ) ≠ 0)
  have hp := continued_horizon_eq_patch d.continuous d.w (horizonExpansionAnchor d)
    (horizonExpansionEnd d) (by dsimp [horizonExpansionAnchor]; linarith) 0 d.zero hn
    d.C_pos d.R_pos d.bound (horizon_expansion_domain d) (horizon_expansion_source d)
  have he : canonicalHorizon d 0 =ᶠ[atBot] (fun X : ℝ => physicalFrobeniusHorizon d.w 0 X) := by
    filter_upwards [eventually_lt_atBot (horizonExpansionEnd d)] with X hX
    exact hp hX
  have hd : deriv (canonicalHorizon d 0) =ᶠ[atBot]
      (fun X : ℝ => physicalFrobeniusHorizonState d.w 0 X) := by
    filter_upwards [eventually_lt_atBot (horizonExpansionEnd d)] with X hX
    have hl := (physical_frobenius_horizon_derivative d.w 0 X d.C_pos d.R_pos d.bound
      (by simpa [Complex.norm_exp] using horizon_expansion_domain d X hX)).comp_ofReal
    have hnear : canonicalHorizon d 0 =ᶠ[𝓝 X]
        (fun Y : ℝ => physicalFrobeniusHorizon d.w 0 Y) := by
      filter_upwards [eventually_lt_nhds hX] with Y hY
      exact hp hY
    exact (hl.congr_of_eventuallyEq hnear).deriv
  exact ⟨(static_horizon_patch_zero_unit_state d).1.congr' he.symm,
    (static_horizon_patch_zero_unit_state d).2.congr' hd.symm⟩

end RWZ
