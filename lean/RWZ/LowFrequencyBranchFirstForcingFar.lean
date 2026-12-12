import RWZ.LowFrequencyBranchFirstForcingSwap

namespace RWZ.LowFrequencyBranchFirst.Forcing
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

noncomputable def zeroProfileDensity (ell : ℕ) (ν A σ t u : ℝ) : ℂ :=
  lowFrequencyAmplitudeVerticalKernel ell ν A σ t u*lowFrequencyAmplitudeVerticalR ell ν A σ u*
    lowFrequencyAmplitudeVerticalZeroRatio ell A σ u

theorem actual_zero_profile_density_identity (ell : ℕ) (ν A σ t u : ℝ) :
    zeroProfileDensity ell ν A σ t u=
      lowFrequencyAmplitudeVerticalKernel ell ν A σ t u*lowFrequencyAmplitudeVerticalR ell ν A σ u*
        lowFrequencyAmplitudeVerticalE ell ν A σ u+swapDensity ell ν A σ t u := by
  unfold zeroProfileDensity swapDensity
  ring

theorem actual_zero_profile_forcing_tails_integrable (ell : ℕ) (hell : 2 ≤ ell)
    {A σ t : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (ht : 0 ≤ t) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ T : ℝ, t ≤ T →
      IntegrableOn (zeroProfileDensity ell ν A σ t) (Ioi T) ∧
      IntegrableOn (FreePath.forcingDensity ell ν A σ) (Ioi T) := by
  obtain ⟨C,_hC,hswap⟩ := actual_swap_tail ell hell hA hσ
  filter_upwards [hswap,FreePath.actual_forcing_tail_integrable ell hell hA hσ ht] with ν hs hf
  intro T htT
  refine ⟨?_,(hf T htT).2⟩
  apply ((hf T htT).1.add (hs t T ht htT).1).congr
  exact Eventually.of_forall (fun u => (actual_zero_profile_density_identity ell ν A σ t u).symm)

/-- Actual linearized forcing against the SAME E0, not against a chosen
unit profile, has the closed free-forcing far model. The Enu/E0 exchange
uses proved unit gains only in this far tail. -/
theorem actual_matched_zero_profile_forcing_tendsto (ell : ℕ) (hell : 2 ≤ ell)
    {A σ t : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (ht : 0 ≤ t) :
    Tendsto (fun R : ℝ => R^3*‖(∫ u : ℝ in Ioi (R^2),zeroProfileDensity ell (1/R^3) A σ t u)-
      ∫ u : ℝ in Ioi (R^2),FreePath.forcingDensity ell (1/R^3) A σ u‖) atTop (𝓝 0) := by
  have hf := FreePath.actual_matched_forcing_model_tendsto ell hell hA hσ ht
  have hs := actual_matched_swap_tendsto ell hell hA hσ ht
  obtain ⟨C,_hC,hswap⟩ := actual_swap_tail ell hell hA hσ
  have hb : ∀ᶠ R : ℝ in atTop,
      0 ≤ R^3*‖(∫ u : ℝ in Ioi (R^2),zeroProfileDensity ell (1/R^3) A σ t u)-
        ∫ u : ℝ in Ioi (R^2),FreePath.forcingDensity ell (1/R^3) A σ u‖ ∧
      R^3*‖(∫ u : ℝ in Ioi (R^2),zeroProfileDensity ell (1/R^3) A σ t u)-
        ∫ u : ℝ in Ioi (R^2),FreePath.forcingDensity ell (1/R^3) A σ u‖ ≤
      R^3*‖(∫ u : ℝ in Ioi (R^2),lowFrequencyAmplitudeVerticalKernel ell (1/R^3) A σ t u*
          lowFrequencyAmplitudeVerticalR ell (1/R^3) A σ u*lowFrequencyAmplitudeVerticalE ell (1/R^3) A σ u)-
        ∫ u : ℝ in Ioi (R^2),FreePath.forcingDensity ell (1/R^3) A σ u‖+
      R^3*‖∫ u : ℝ in Ioi (R^2),swapDensity ell (1/R^3) A σ t u‖ := by
    filter_upwards [eventually_ge_atTop (1:ℝ),Far.cubic_frequency_tendsto.eventually hswap,
      Far.cubic_frequency_tendsto.eventually (FreePath.actual_forcing_tail_integrable ell hell hA hσ ht),
      (tendsto_pow_atTop (by norm_num : 2≠0)).eventually (eventually_ge_atTop t)] with R hR hs0 hf0 htR
    constructor
    · positivity
    · have hi : (∫ u : ℝ in Ioi (R^2),zeroProfileDensity ell (1/R^3) A σ t u)=
          (∫ u : ℝ in Ioi (R^2),lowFrequencyAmplitudeVerticalKernel ell (1/R^3) A σ t u*
            lowFrequencyAmplitudeVerticalR ell (1/R^3) A σ u*lowFrequencyAmplitudeVerticalE ell (1/R^3) A σ u)+
          ∫ u : ℝ in Ioi (R^2),swapDensity ell (1/R^3) A σ t u := by
        simp_rw [actual_zero_profile_density_identity]
        exact MeasureTheory.integral_add (hf0 (R^2) htR).1 (hs0 t (R^2) ht htR).1
      rw [hi,←mul_add]
      apply mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [add_sub_right_comm]
      exact norm_add_le _ _
  exact squeeze_zero' (hb.mono (fun _ h => h.1)) (hb.mono (fun _ h => h.2))
    (by simpa only [add_zero] using hf.add hs)

end RWZ.LowFrequencyBranchFirst.Forcing
