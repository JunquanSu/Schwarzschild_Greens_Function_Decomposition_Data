import RWZ.LowFrequencyAmplitudeOriginIntegralContinuity

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

noncomputable def lowFrequencyAmplitudeOriginIntegrand (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y ν : ℝ) : ℂ := Complex.exp (-(ν:ℂ)*(T:ℂ))*
  (ContinuedUP.green p ell hell 1 (-(ν:ℂ)) X Y-ContinuedUP.green p ell hell (-1) (-(ν:ℂ)) X Y)

noncomputable def lowFrequencyAmplitudeOriginZeroIntegrand (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) : ℝ → ℂ := by
  classical
  exact Function.update (lowFrequencyAmplitudeOriginIntegrand p ell hell T X Y) 0 0

theorem low_frequency_amplitude_origin_zero_integrand_eq (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) {ν : ℝ} (hν : ν ≠ 0) :
    lowFrequencyAmplitudeOriginZeroIntegrand p ell hell T X Y ν=
      lowFrequencyAmplitudeOriginIntegrand p ell hell T X Y ν := by
  classical
  simp only [lowFrequencyAmplitudeOriginZeroIntegrand,Function.update_of_ne hν]

theorem low_frequency_amplitude_origin_zero_integrand_zero (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) : lowFrequencyAmplitudeOriginZeroIntegrand p ell hell T X Y 0=0 := by
  classical
  simp [lowFrequencyAmplitudeOriginZeroIntegrand]

theorem low_frequency_amplitude_actual_origin_integrand_zero_limit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) :
    Tendsto (lowFrequencyAmplitudeOriginIntegrand p ell hell T X Y) (𝓝[>] 0) (𝓝 0) := by
  have hExp : Continuous (fun ν : ℝ => Complex.exp (-(ν:ℂ)*(T:ℂ))) := by fun_prop
  have h := ((hExp.tendsto 0).mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).mul
    (low_frequency_amplitude_actual_origin_parity_green_jump_zero p ell hell X Y)
  simpa only [mul_zero] using h

/-- The physical frequency window and BOTH bank bounds are outputs from
the actual v5 limits/nonzero full W, not assumptions of the IR consumer. -/
theorem low_frequency_amplitude_actual_origin_integral_window (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ε < (1/4:ℝ) ∧ ∀ ν : ℝ, 0 < ν → ν ≤ ε →
      ContinuedUP.fullW p ell hell 1 (-(ν:ℂ)) ≠ 0 ∧
      ContinuedUP.fullW p ell hell (-1) (-(ν:ℂ)) ≠ 0 ∧
      ‖ContinuedUP.green p ell hell 1 (-(ν:ℂ)) X Y‖ ≤ ‖staticInfinityGreen p ell hell X Y‖+1 ∧
      ‖ContinuedUP.green p ell hell (-1) (-(ν:ℂ)) X Y‖ ≤ ‖staticInfinityGreen p ell hell X Y‖+1 := by
  have he := (low_frequency_amplitude_actual_origin_parity_fullW_nonzero p ell hell (σ:=1) (Or.inl rfl)).and
    ((low_frequency_amplitude_actual_origin_parity_fullW_nonzero p ell hell (σ:= -1) (Or.inr rfl)).and
      ((low_frequency_amplitude_actual_origin_parity_green_bound p ell hell (σ:=1) (Or.inl rfl) X Y).and
        (low_frequency_amplitude_actual_origin_parity_green_bound p ell hell (σ:= -1) (Or.inr rfl) X Y)))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhdsWithin_iff.mp he
  let ε := min r (1/4:ℝ)/2
  have hmin : 0 < min r (1/4:ℝ) := lt_min hr (by norm_num)
  have hε : 0 < ε := half_pos hmin
  have hεr : ε < r := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hεq : ε < (1/4:ℝ) := (half_lt_self hmin).trans_le (min_le_right _ _)
  refine ⟨ε,hε,hεq,fun ν hν hνε => ?_⟩
  apply hb
  exact ⟨by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hν] using
    (hνε.trans_lt hεr),hν⟩

theorem low_frequency_amplitude_origin_integrand_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) {ε ν : ℝ} (hν : 0 ≤ ν) (hνε : ν ≤ ε)
    (hplus : ‖ContinuedUP.green p ell hell 1 (-(ν:ℂ)) X Y‖ ≤ ‖staticInfinityGreen p ell hell X Y‖+1)
    (hminus : ‖ContinuedUP.green p ell hell (-1) (-(ν:ℂ)) X Y‖ ≤ ‖staticInfinityGreen p ell hell X Y‖+1) :
    ‖lowFrequencyAmplitudeOriginIntegrand p ell hell T X Y ν‖ ≤
      (2*(‖staticInfinityGreen p ell hell X Y‖+1))*Real.exp (|T| * ε) := by
  have hExp : ‖Complex.exp (-(ν:ℂ)*(T:ℂ))‖ ≤ Real.exp (|T| * ε) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.neg_im,
      Complex.ofReal_im,neg_zero,mul_zero,sub_zero]
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs T) hν,
      mul_le_mul_of_nonneg_left hνε (abs_nonneg T)]
  rw [lowFrequencyAmplitudeOriginIntegrand,norm_mul]
  have hb := (norm_sub_le _ _).trans (add_le_add hplus hminus)
  exact (mul_le_mul hExp hb (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)

end RWZ
