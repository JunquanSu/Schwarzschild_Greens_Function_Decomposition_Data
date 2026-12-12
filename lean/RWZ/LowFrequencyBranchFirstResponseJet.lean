import RWZ.LowFrequencyBranchFirstResponseLog
import RWZ.LowFrequencyAmplitudeBankSeedClamp

namespace RWZ.LowFrequencyBranchFirst.Response
open Set Filter
open scoped Topology

noncomputable def ratioFirst (ell : ℕ) (ν A σ t : ℝ) : ℂ :=
  (lowFrequencyAmplitudeVerticalE ell ν A σ t-lowFrequencyAmplitudeVerticalZeroRatio ell A σ t)/(-(ν:ℂ))-
    lowFrequencyAmplitudeActualNIALogPhase ν σ*lowFrequencyAmplitudeVerticalZeroRatio ell A σ t

private theorem first_response_algebra (s L E E0 R : ℂ) (hs : s≠0) (hd : 1-s*L≠0)
    (h : (1-s*L)*E=E0-s*R) :
    (E-E0)/s-L*E0=(s*L^2*E0-R)/(1-s*L) := by
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp [hs,hd]
  linear_combination h

/-- Actual first frequency profile of the SAME selected Volterra ratio.
Both logarithmic powers are controlled before division; the logarithm
multiplies the actual E_nu in the exact response, never an assigned unit. -/
theorem actual_ratio_first_limit (ell : ℕ) (hell : 2≤ell) :
    ∃ C : ℂ,∀ A : ℝ,0<A → ∀ σ : ℝ,(σ=1 ∨ σ= -1) →
      ∀ t : ℝ,0≤t → Tendsto (fun ν : ℝ => ratioFirst ell ν A σ t) (𝓝[>] 0)
        (𝓝 (-zeroResponse ell C A σ t)) := by
  obtain ⟨C,hR⟩ := actual_clamped_inverse_limit ell hell
  refine ⟨C,fun A hA σ hσ t ht => ?_⟩
  have hnum := ((actual_log_square_factor_small σ).mul_const
    (lowFrequencyAmplitudeVerticalZeroRatio ell A σ t)).sub (hR A hA σ hσ t)
  simp only [zero_mul,zero_sub] at hnum
  have hlim := hnum.div (actual_log_denominator_limit σ) (by norm_num : (1:ℂ)≠0)
  simp only [div_one] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin,actual_log_denominator_eventually_nonzero σ,
    low_frequency_amplitude_actual_NIA_clamped_renormalized_response ell hell hA hσ]
      with ν hν hd he
  change 0<ν at hν
  have hs : (-(ν:ℂ))≠0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν.ne')
  exact (first_response_algebra (-(ν:ℂ)) (lowFrequencyAmplitudeActualNIALogPhase ν σ)
    (lowFrequencyAmplitudeVerticalE ell ν A σ t) (lowFrequencyAmplitudeVerticalZeroRatio ell A σ t)
    (lowFrequencyAmplitudeActualNIAInverse ell ν A σ (clampedSeed ell ν A σ) t) hs hd (he t ht)).symm

/-- The genuine actual first correction at a real anchor is COMMON
to both physical banks. No phase-only or separate o(1) argument is used. -/
theorem actual_common_anchor_ratio_first_limit (ell : ℕ) (hell : 2≤ell) :
    ∃ C : ℂ,∀ A : ℝ,0<A → ∀ σ : ℝ,(σ=1 ∨ σ= -1) →
      Tendsto (fun ν : ℝ => ratioFirst ell ν A σ 0) (𝓝[>] 0)
        (𝓝 (-zeroResponse ell C A 1 0)) := by
  obtain ⟨C,hlimit⟩ := actual_ratio_first_limit ell hell
  refine ⟨C,fun A hA σ hσ => ?_⟩
  rcases hσ with rfl|rfl
  · exact hlimit A hA 1 (Or.inl rfl) 0 le_rfl
  · have h := hlimit A hA (-1) (Or.inr rfl) 0 le_rfl
    rw [←actual_zero_response_banks ell hell C hA] at h
    exact h

end RWZ.LowFrequencyBranchFirst.Response
