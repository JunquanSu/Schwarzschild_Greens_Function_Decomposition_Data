import RWZ.LowFrequencyBranchFirstPhysicalJump

namespace RWZ.LowFrequencyBranchFirst.Physical
open Set Filter ExteriorJost
open scoped Topology

theorem actual_nonzero_static_anchor (ell : ℕ) (hell : 2≤ell) :
    ∃ A : ℝ,0<A ∧ anchorLeading ell A≠0 := by
  have hv := (static_infinity_actual_mode_normalized .axial ell hell).eventually
    (eventually_gt_nhds (by norm_num : (1/2:ℝ)<1))
  obtain ⟨A,hA,hV⟩ := ((eventually_gt_atTop (0:ℝ)).and hv).exists
  have hVne : staticInfinityMode .axial ell A≠0 := by
    intro hzero
    rw [hzero,mul_zero] at hV
    norm_num at hV
  have hc : lowFrequencyActualUPConstant ell≠0 := by
    unfold lowFrequencyActualUPConstant
    exact_mod_cast (Nat.doubleFactorial_pos (2*ell-1)).ne'
  exact ⟨A,hA,mul_ne_zero hc (Complex.ofReal_ne_zero.mpr hVne)⟩

noncomputable def positiveScaled (ell : ℕ) (ν A : ℝ) : ℂ :=
  (ν:ℂ)^ell*ContinuedUP.value .axial ell 1 (ν:ℂ) A

theorem actual_positive_scaled_limit (ell : ℕ) (hell : 2≤ell) (A : ℝ) :
    Tendsto (fun ν : ℝ => positiveScaled ell ν A) (𝓝[>] 0) (𝓝 (anchorLeading ell A)) := by
  have h := (low_frequency_amplitude_actual_positive_state .axial ell hell (σ:=1) (Or.inl rfl) A).fst_nhds
  exact h

theorem actual_scaled_jump_strength_dictionary (ell : ℕ) (hell : 2≤ell)
    {ν : ℝ} (hν : 0<ν) (A : ℝ) :
    scaledJump ell ν A=((niaStrengthReal .axial ell ν:ℂ)/(ν:ℂ))*
      (Complex.I*(-1:ℂ)^ell*positiveScaled ell ν A) := by
  unfold scaledJump positiveScaled
  rw [(nia_density_up_discontinuity .axial ell hell hν A).1,neg_pow]
  ring

private theorem strength_limit_algebra (ell : ℕ) {L : ℂ} (hL : L≠0) :
    (2*Complex.I*(Real.pi:ℂ)*L)/(Complex.I*(-1:ℂ)^ell*L)=2*(Real.pi:ℂ)*(-1:ℂ)^ell := by
  have hp : (-1:ℂ)^ell≠0 := pow_ne_zero _ (by norm_num)
  have hden : Complex.I*(-1:ℂ)^ell*L≠0 := mul_ne_zero (mul_ne_zero Complex.I_ne_zero hp) hL
  apply (div_eq_iff hden).mpr
  have hpp : (-1:ℂ)^ell*(-1:ℂ)^ell=1 := by rw [←mul_pow];norm_num
  calc
    _ = (2*(Real.pi:ℂ)*Complex.I*L)*1 := by ring
    _ = (2*(Real.pi:ℂ)*Complex.I*L)*((-1:ℂ)^ell*(-1:ℂ)^ell) := by rw [hpp]
    _ = _ := by ring

/-- Actual physical RW strength slope. The positive companion and its
nonzero unit normalization are derived, the full scaled bank jump is
consumed, and the factor (-1)^ell is retained in phase, not just norm. -/
theorem actual_RW_strength_complex_first (ell : ℕ) (hell : 2≤ell) :
    Tendsto (fun ν : ℝ => (niaStrengthReal .axial ell ν:ℂ)/(ν:ℂ)) (𝓝[>] 0)
      (𝓝 (2*(Real.pi:ℂ)*(-1:ℂ)^ell)) := by
  obtain ⟨A,hA,hL⟩ := actual_nonzero_static_anchor ell hell
  have hP := actual_positive_scaled_limit ell hell A
  have hp : (-1:ℂ)^ell≠0 := pow_ne_zero _ (by norm_num)
  have hden : Complex.I*(-1:ℂ)^ell*anchorLeading ell A≠0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero hp) hL
  have h := (actual_scaled_up_jump_first ell hell hA).div
    (hP.const_mul (Complex.I*(-1:ℂ)^ell)) hden
  rw [strength_limit_algebra ell hL] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,hP.eventually (eventually_ne_nhds hL)] with ν hν hPne
  have hdenν : Complex.I*(-1:ℂ)^ell*positiveScaled ell ν A≠0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero hp) hPne
  exact (div_eq_iff hdenν).mpr (actual_scaled_jump_strength_dictionary ell hell hν A)

end RWZ.LowFrequencyBranchFirst.Physical
