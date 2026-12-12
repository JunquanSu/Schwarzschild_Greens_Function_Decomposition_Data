import RWZ.LowFrequencyAmplitudeBankResolventLog

namespace RWZ
open Set Filter
open scoped Topology

/-- Literal actual forcing seed. Its fixed-frequency boundedness below
does not assert a frequency-uniform logarithmic bound or a first jet. -/
noncomputable def lowFrequencyAmplitudeActualNIAResponseSeed (ell : ℕ) (ν A σ : ℝ)
    (L : ℂ) (t : ℝ) : ℂ :=
  lowFrequencyAmplitudeActualNIAForcing ell ν A σ t / (-(ν : ℂ)) + L

/-- Physical negative-frequency logarithm, with right k bank sigma=+1. -/
noncomputable def lowFrequencyAmplitudeActualNIALogPhase (ν σ : ℝ) : ℂ :=
  (Real.log ν : ℂ) - Complex.I * (σ : ℂ) * (Real.pi : ℂ)

theorem low_frequency_amplitude_actual_NIA_response_seed_dictionary (ell : ℕ)
    {ν : ℝ} (hν : 0<ν) (A σ : ℝ) (L : ℂ) (t : ℝ) :
    (-(ν : ℂ))*(lowFrequencyAmplitudeActualNIAResponseSeed ell ν A σ L t-L)=
      lowFrequencyAmplitudeActualNIAForcing ell ν A σ t := by
  have hs : -(ν : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν.ne')
  simp only [lowFrequencyAmplitudeActualNIAResponseSeed,add_sub_cancel_right]
  rw [mul_div_cancel₀ _ hs]

theorem low_frequency_amplitude_actual_NIA_response_seed_control (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ L : ℂ,
      Continuous (lowFrequencyAmplitudeActualNIAResponseSeed ell ν A σ L) ∧
      ∀ t, ‖lowFrequencyAmplitudeActualNIAResponseSeed ell ν A σ L t‖ ≤
        D * ‖(-(ν : ℂ))⁻¹‖ + ‖L‖ := by
  obtain ⟨D,hD,he⟩ := low_frequency_amplitude_actual_NIA_forcing_control ell hell hA hσ
  refine ⟨D,hD,he.mono ?_⟩
  intro ν hν L
  refine ⟨(hν.1.div_const _).add continuous_const,fun t => ?_⟩
  change ‖lowFrequencyAmplitudeActualNIAForcing ell ν A σ t / (-(ν : ℂ)) + L‖ ≤ _
  apply (norm_add_le _ _).trans
  apply add_le_add_right
  rw [div_eq_mul_inv,norm_mul]
  exact mul_le_mul_of_nonneg_right (hν.2 t) (norm_nonneg _)

end RWZ
