import RWZ.LowFrequencyAmplitudeBankZeroSeedResponse

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

/-- Extension of the sealed zero-frequency locality proof to a literal
supported kernel. This algebra compares the SAME explicit Nat.rec series,
not a newly selected inverse or an assumed Volterra solution. -/
private theorem supported_inverse_seed_locality (K : ℝ → ℝ → ℂ)
    (hK : ∀ X u : ℝ,X≤u → K X u=0) (g h : ℝ → ℂ) {X0 : ℝ}
    (hseed : ∀ X,X≤X0 → g X=h X) :
    lowFrequencyAmplitudeResolvent K g X0=lowFrequencyAmplitudeResolvent K h X0 := by
  have hn (n : ℕ) : ∀ X : ℝ,X≤X0 →
      lowFrequencyAmplitudeResolventTerm K g n X=lowFrequencyAmplitudeResolventTerm K h n X := by
    induction n with
    | zero => exact hseed
    | succ n ih =>
      intro X hX
      change (∫ u,K X u*lowFrequencyAmplitudeResolventTerm K g n u)=
        ∫ u,K X u*lowFrequencyAmplitudeResolventTerm K h n u
      apply integral_congr_ae
      exact Eventually.of_forall (fun u => by
        dsimp only
        by_cases hXu : X≤u
        · rw [hK X u hXu,zero_mul,zero_mul]
        · rw [ih u ((lt_of_not_ge hXu).le.trans hX)])
  unfold lowFrequencyAmplitudeResolvent
  exact tsum_congr (fun n => hn n X0 le_rfl)

/-- SAME actual inverse locality at ALL real frequency parameters.
Only the exact triangular support is used, so this identity requires no
frequency-neighbourhood or source regularity/matching premise. It does
not assert global analytic/L1 inverse properties at arbitrary frequency. -/
theorem low_frequency_amplitude_actual_inverse_seed_locality (ell : ℕ) (ν A σ : ℝ)
    {g h : ℝ → ℂ} {t : ℝ} (hseed : ∀ u,t≤u → g u=h u) :
    lowFrequencyAmplitudeActualNIAInverse ell ν A σ g t=
      lowFrequencyAmplitudeActualNIAInverse ell ν A σ h t := by
  apply supported_inverse_seed_locality (lowFrequencyAmplitudeVerticalInteraction ell ν A σ)
  · intro X u hXu
    unfold lowFrequencyAmplitudeVerticalInteraction
    rw [low_frequency_amplitude_vertical_kernel_zero ell ν A σ
      ((neg_le_neg hXu).trans (le_max_left _ _))]
    simp
  · intro X hX
    exact hseed (-X) (by linarith)

theorem low_frequency_amplitude_actual_inverse_seed_clamp (ell : ℕ) (ν A σ : ℝ)
    (g : ℝ → ℂ) {t : ℝ} (ht : 0≤t) :
    lowFrequencyAmplitudeActualNIAInverse ell ν A σ (fun u => g (max u 0)) t=
      lowFrequencyAmplitudeActualNIAInverse ell ν A σ g t := by
  apply low_frequency_amplitude_actual_inverse_seed_locality ell ν A σ
  intro u hu
  rw [max_eq_left (ht.trans hu)]

noncomputable def lowFrequencyAmplitudeClampedNIAResponseSeed (ell : ℕ) (ν A σ u : ℝ) : ℂ :=
  lowFrequencyAmplitudeActualNIAResponseSeed ell ν A σ (lowFrequencyAmplitudeActualNIALogPhase ν σ) (max u 0)

/-- Literal dictionary to the actual producer forcing. The max is in
the SPATIAL ray argument; the bank Log phase retains -i*sigma*pi. -/
theorem low_frequency_amplitude_actual_clamped_seed_dictionary (ell : ℕ) (ν A σ u : ℝ) :
    lowFrequencyAmplitudeClampedNIAResponseSeed ell ν A σ u=
      LowFrequencyBranchFirst.Matched.actualForcing ell ν A σ (max u 0)/(-(ν:ℂ))+
        (Real.log ν:ℂ)-((σ*Real.pi:ℝ):ℂ)*Complex.I := by
  unfold lowFrequencyAmplitudeClampedNIAResponseSeed lowFrequencyAmplitudeActualNIAResponseSeed
    lowFrequencyAmplitudeActualNIALogPhase
  rw [←low_frequency_amplitude_actual_seed_forcing_dictionary ell ν A σ (le_max_right _ _)]
  push_cast
  ring

/-- The actual renormalized response with the CLAMPED real seed that
the proved uniform log-bound controls. No nonzero-frequency inverse
limit or shared first jet is a premise or conclusion of this identity. -/
theorem low_frequency_amplitude_actual_NIA_clamped_renormalized_response (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ t : ℝ,0≤t →
      (1-(-(ν:ℂ))*lowFrequencyAmplitudeActualNIALogPhase ν σ)*lowFrequencyAmplitudeVerticalE ell ν A σ t=
        lowFrequencyAmplitudeVerticalZeroRatio ell A σ t-(-(ν:ℂ))*
          lowFrequencyAmplitudeActualNIAInverse ell ν A σ (lowFrequencyAmplitudeClampedNIAResponseSeed ell ν A σ) t := by
  filter_upwards [low_frequency_amplitude_actual_NIA_renormalized_response ell hell hA hσ] with ν hν t ht
  have he := low_frequency_amplitude_actual_inverse_seed_clamp ell ν A σ
    (lowFrequencyAmplitudeActualNIAResponseSeed ell ν A σ (lowFrequencyAmplitudeActualNIALogPhase ν σ)) ht
  exact (hν t ht).trans (congrArg (fun z : ℂ => lowFrequencyAmplitudeVerticalZeroRatio ell A σ t-(-(ν:ℂ))*z) he.symm)


end RWZ
