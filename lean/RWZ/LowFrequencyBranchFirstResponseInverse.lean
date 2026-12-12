import RWZ.LowFrequencyBranchFirstResponseSeed

namespace RWZ.LowFrequencyBranchFirst.Response
open Set Filter
open scoped Topology

noncomputable def zeroResponse (ell : ℕ) (C : ℂ) (A σ t : ℝ) : ℂ :=
  lowFrequencyAmplitudeActualNIAInverse ell 0 A σ (limitSeed ell C A σ) t

/-- Actual ordered inverse continuity is consumed with the actual
frequency seed. Its common logarithmic majorant, fixed-frequency
continuity and pointwise limit have all been proved, not assumed. -/
theorem actual_clamped_inverse_limit (ell : ℕ) (hell : 2≤ell) :
    ∃ C : ℂ,∀ A : ℝ,0<A → ∀ σ : ℝ,(σ=1 ∨ σ= -1) → ∀ t : ℝ,
      Tendsto (fun ν : ℝ => lowFrequencyAmplitudeActualNIAInverse ell ν A σ
        (clampedSeed ell ν A σ) t) (𝓝[>] 0) (𝓝 (zeroResponse ell C A σ t)) := by
  obtain ⟨C,hlimit⟩ := actual_clamped_seed_pointwise ell hell
  refine ⟨C,fun A hA σ hσ t => ?_⟩
  obtain ⟨D,hD,hbound⟩ := actual_clamped_seed_log_bound ell hell hA hσ
  have hg : ∀ᶠ ν : ℝ in 𝓝[>] 0,Continuous (clampedSeed ell ν A σ) ∧
      ∀ u : ℝ,‖clampedSeed ell ν A σ u‖≤D*lowFrequencyAmplitudeResolventLogWeight u := by
    filter_upwards [hbound,actual_clamped_seed_continuous ell hell hA hσ] with ν hb hc
    exact ⟨hc,hb⟩
  have hb0 (u : ℝ) : ‖limitSeed ell C A σ u‖≤D*lowFrequencyAmplitudeResolventLogWeight u := by
    apply le_of_tendsto (hlimit A hA σ hσ u).norm
    filter_upwards [hbound] with ν hν
    exact hν u
  exact low_frequency_amplitude_actual_NIA_inverse_log_limit ell hell hA hσ hD.le hg
    (actual_limit_seed_continuous ell hell C hA) hb0 (hlimit A hA σ hσ) t

/-- The two ACTUAL zero inverse responses at a common real anchor
agree on the selected seed. This uses the genuine static Green contour
consumer; spatial analyticity alone would not prove inverse equality. -/
theorem actual_zero_response_banks (ell : ℕ) (hell : 2≤ell) (C : ℂ)
    {A : ℝ} (hA : 0<A) : zeroResponse ell C A 1 0=zeroResponse ell C A (-1) 0 :=
  low_frequency_amplitude_actual_seed_zero_response ell hell C hA

theorem actual_common_clamped_inverse_limit (ell : ℕ) (hell : 2≤ell) :
    ∃ C : ℂ,∀ A : ℝ,0<A → ∀ σ : ℝ,(σ=1 ∨ σ= -1) →
      Tendsto (fun ν : ℝ => lowFrequencyAmplitudeActualNIAInverse ell ν A σ
        (clampedSeed ell ν A σ) 0) (𝓝[>] 0) (𝓝 (zeroResponse ell C A 1 0)) := by
  obtain ⟨C,hlimit⟩ := actual_clamped_inverse_limit ell hell
  refine ⟨C,fun A hA σ hσ => ?_⟩
  rcases hσ with rfl|rfl
  · exact hlimit A hA 1 (Or.inl rfl) 0
  · have h := hlimit A hA (-1) (Or.inr rfl) 0
    rw [←actual_zero_response_banks ell hell C hA] at h
    exact h

end RWZ.LowFrequencyBranchFirst.Response
