import RWZ.LowFrequencyBranchFirstResponseJet

namespace RWZ.LowFrequencyBranchFirst.Response
open Set Filter
open scoped Topology

noncomputable def zeroAnchor (ell : ℕ) (A : ℝ) : ℂ := Forcing.commonZeroRatio ell (A:ℂ)

theorem actual_zero_anchor_dictionary (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    lowFrequencyAmplitudeVerticalZeroRatio ell A σ 0=zeroAnchor ell A := by
  simpa only [zeroAnchor,exteriorRayPoint,zero_mul,mul_zero,add_zero,Complex.ofReal_zero] using
    Forcing.actual_zero_ratio_common_field ell hell hA hσ (by norm_num : (0:ℝ)≤0)

theorem actual_bank_log_difference (ν : ℝ) :
    lowFrequencyAmplitudeActualNIALogPhase ν 1-lowFrequencyAmplitudeActualNIALogPhase ν (-1)=
      -2*Complex.I*(Real.pi:ℂ) := by
  simp only [lowFrequencyAmplitudeActualNIALogPhase,Complex.ofReal_one,Complex.ofReal_neg]
  ring

private theorem bank_jump_algebra (ep em z lp lm v : ℂ) (hv : v≠0)
    (hl : lp-lm= -2*Complex.I*(Real.pi:ℂ)) :
    (ep-em)/v=2*Complex.I*(Real.pi:ℂ)*z-
      (((ep-z)/(-v)-lp*z)-((em-z)/(-v)-lm*z)) := by
  have hp : lp=lm-2*Complex.I*(Real.pi:ℂ) := by linear_combination hl
  rw [hp]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp [hv]
  ring

theorem actual_ratio_jump_identity (ell : ℕ) (hell : 2≤ell)
    {A ν : ℝ} (hA : 0<A) (hν : 0<ν) :
    (lowFrequencyAmplitudeVerticalE ell ν A 1 0-lowFrequencyAmplitudeVerticalE ell ν A (-1) 0)/(ν:ℂ)=
      2*Complex.I*(Real.pi:ℂ)*zeroAnchor ell A-
        (ratioFirst ell ν A 1 0-ratioFirst ell ν A (-1) 0) := by
  unfold ratioFirst
  rw [actual_zero_anchor_dictionary ell hell hA (Or.inl rfl),
    actual_zero_anchor_dictionary ell hell hA (Or.inr rfl)]
  exact bank_jump_algebra _ _ _ _ _ _ (Complex.ofReal_ne_zero.mpr hν.ne') (actual_bank_log_difference ν)

/-- Actual right-minus-left ratio jump at first order. The common
first correction has been proved through the SAME true inverse; the
coefficient is not inferred from two independent o(1) bank errors. -/
theorem actual_ratio_jump_first (ell : ℕ) (hell : 2≤ell)
    {A : ℝ} (hA : 0<A) :
    Tendsto (fun ν : ℝ =>
      (lowFrequencyAmplitudeVerticalE ell ν A 1 0-lowFrequencyAmplitudeVerticalE ell ν A (-1) 0)/(ν:ℂ))
      (𝓝[>] 0) (𝓝 (2*Complex.I*(Real.pi:ℂ)*zeroAnchor ell A)) := by
  obtain ⟨C,hfirst⟩ := actual_common_anchor_ratio_first_limit ell hell
  have hd := (hfirst A hA 1 (Or.inl rfl)).sub (hfirst A hA (-1) (Or.inr rfl))
  simp only [sub_self] at hd
  have h := (tendsto_const_nhds (x:=2*Complex.I*(Real.pi:ℂ)*zeroAnchor ell A)).sub hd
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ν hν
  exact (actual_ratio_jump_identity ell hell hA hν).symm

end RWZ.LowFrequencyBranchFirst.Response
