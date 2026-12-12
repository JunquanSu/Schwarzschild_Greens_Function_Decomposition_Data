import RWZ.LowFrequencyAmplitudeBankResponseSeed

namespace RWZ
open Set Filter
open scoped Topology

/-- Exact same-family response. The divergent logarithm multiplies the
actual Enu. No operator-rate or forcing asymptotic is a premise. -/
theorem low_frequency_amplitude_actual_NIA_response_exact (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ t : ℝ, 0≤t → ∀ L : ℂ,
      (1-(-(ν : ℂ))*L)*lowFrequencyAmplitudeVerticalE ell ν A σ t =
        lowFrequencyAmplitudeVerticalZeroRatio ell A σ t - (-(ν : ℂ))*
          lowFrequencyAmplitudeActualNIAInverse ell ν A σ
            (lowFrequencyAmplitudeActualNIAResponseSeed ell ν A σ L) t := by
  obtain ⟨D,hD,hforce⟩ := low_frequency_amplitude_actual_NIA_forcing_control ell hell hA hσ
  filter_upwards [self_mem_nhdsWithin,hforce,
    low_frequency_amplitude_actual_NIA_inverse_add ell hell hA hσ,
    low_frequency_amplitude_actual_NIA_inverse_constant ell hell hA hσ,
    low_frequency_amplitude_actual_NIA_inverse_difference ell hell hA hσ] with ν hν hf ha hc hd t ht L
  change 0<ν at hν
  have hs : -(ν : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν.ne')
  have hg := ha (fun u => (-(ν : ℂ))⁻¹*lowFrequencyAmplitudeActualNIAForcing ell ν A σ u)
    (fun _ => L) (continuous_const.mul hf.1) continuous_const
    (‖(-(ν : ℂ))⁻¹‖*D) ‖L‖ (mul_nonneg (norm_nonneg _) hD.le) (norm_nonneg _)
    (fun u => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf.2 u) (norm_nonneg _))
    (fun _ => le_rfl) t
  have he := hd t ht
  rw [low_frequency_amplitude_actual_NIA_inverse_mul,hc t ht L] at hg
  have hseed : (fun u => (-(ν : ℂ))⁻¹*lowFrequencyAmplitudeActualNIAForcing ell ν A σ u+L)=
      lowFrequencyAmplitudeActualNIAResponseSeed ell ν A σ L := by
    funext u
    simp only [lowFrequencyAmplitudeActualNIAResponseSeed,div_eq_mul_inv,mul_comm]
  rw [hseed] at hg
  calc
    (1-(-(ν : ℂ))*L)*lowFrequencyAmplitudeVerticalE ell ν A σ t =
        lowFrequencyAmplitudeVerticalE ell ν A σ t-
          (-(ν : ℂ))*L*lowFrequencyAmplitudeVerticalE ell ν A σ t := by ring
    _ = lowFrequencyAmplitudeVerticalZeroRatio ell A σ t-
        lowFrequencyAmplitudeActualNIAInverse ell ν A σ (lowFrequencyAmplitudeActualNIAForcing ell ν A σ) t-
          (-(ν : ℂ))*L*lowFrequencyAmplitudeVerticalE ell ν A σ t := by
      linear_combination he
    _ = lowFrequencyAmplitudeVerticalZeroRatio ell A σ t-(-(ν : ℂ))*
        lowFrequencyAmplitudeActualNIAInverse ell ν A σ
          (lowFrequencyAmplitudeActualNIAResponseSeed ell ν A σ L) t := by
      rw [hg,mul_add,←mul_assoc, mul_inv_cancel₀ hs]
      ring

/-- Physical branch phase specialization; the shared first remainder
of this literal actual seed remains a separate obligation. -/
theorem low_frequency_amplitude_actual_NIA_renormalized_response (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ t : ℝ, 0≤t →
      (1-(-(ν : ℂ))*lowFrequencyAmplitudeActualNIALogPhase ν σ)*
        lowFrequencyAmplitudeVerticalE ell ν A σ t =
      lowFrequencyAmplitudeVerticalZeroRatio ell A σ t-(-(ν : ℂ))*
        lowFrequencyAmplitudeActualNIAInverse ell ν A σ
          (lowFrequencyAmplitudeActualNIAResponseSeed ell ν A σ
            (lowFrequencyAmplitudeActualNIALogPhase ν σ)) t := by
  filter_upwards [low_frequency_amplitude_actual_NIA_response_exact ell hell hA hσ] with ν hν t ht
  exact hν t ht _

end RWZ
