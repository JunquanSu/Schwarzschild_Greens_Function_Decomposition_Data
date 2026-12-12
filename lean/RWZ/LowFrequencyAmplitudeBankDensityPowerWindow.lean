import RWZ.LowFrequencyAmplitudeBankDensityPowerLiteral

namespace RWZ
open Set Filter
open scoped Topology

/-- The positive projection is chosen from the proved physical phase.
The frequency window and lower coefficient are actual outputs. -/
theorem low_frequency_amplitude_actual_PIA_origin_lower_window (p : Parity) (ell : ℕ)
    (hell : 2≤ell) (T X Y : ℝ) : ∃ ε a : ℝ, 0<ε ∧ ε<(1/4:ℝ) ∧ 0<a ∧
    ∀ ν : ℝ, 0<ν → ν≤ε →
      a/ν≤((-1:ℂ)^ell*lowFrequencyAmplitudeOriginPIADensity p ell ν T X Y).re ∧
      a/ν≤‖lowFrequencyAmplitudeOriginPIADensity p ell ν T X Y‖ := by
  let A := lowFrequencyAmplitudePIAOriginMagnitude p ell X Y
  have hA : 0<A := (low_frequency_amplitude_density_origin_magnitudes_positive p ell hell X Y).1
  have he := (tendsto_order.mp
    (low_frequency_amplitude_actual_PIA_signed_origin_power_limit p ell hell T X Y)).1
      (A/2) (half_lt_self hA)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhdsWithin_iff.mp he
  let ε := min r (1/4:ℝ)/2
  have hm : 0<min r (1/4:ℝ) := lt_min hr (by norm_num)
  have hε : 0<ε := half_pos hm
  have hεr : ε<r := (half_lt_self hm).trans_le (min_le_left _ _)
  have hεq : ε<(1/4:ℝ) := (half_lt_self hm).trans_le (min_le_right _ _)
  refine ⟨ε,A/2,hε,hεq,half_pos hA,fun ν hν hνε => ?_⟩
  have hs : A/2<ν^(2*ell)*
      ((-1:ℂ)^ell*lowFrequencyAmplitudeOriginPIADensity p ell ν T X Y).re := hb
    ⟨by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hν] using
      (hνε.trans_lt hεr),hν⟩
  have hp : ν^(2*ell)≤ν := by
    have hn : 1≤2*ell := by omega
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2*ell≠0)
    rw [hn,pow_succ]
    exact mul_le_of_le_one_left hν.le (pow_le_one₀ hν.le (by linarith : ν≤1))
  have hF : 0<((-1:ℂ)^ell*lowFrequencyAmplitudeOriginPIADensity p ell ν T X Y).re :=
    pos_of_mul_pos_right ((half_pos hA).trans hs) (pow_nonneg hν.le _)
  have hl : A/2/ν≤((-1:ℂ)^ell*lowFrequencyAmplitudeOriginPIADensity p ell ν T X Y).re := by
    apply (div_le_iff₀ hν).mpr
    nlinarith [mul_le_mul_of_nonneg_right hp hF.le]
  refine ⟨hl,hl.trans ?_⟩
  calc
    _ ≤ ‖(-1:ℂ)^ell*lowFrequencyAmplitudeOriginPIADensity p ell ν T X Y‖ := Complex.re_le_norm _
    _ = _ := by simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]

end RWZ
