import RWZ.LowFrequencyAmplitudeBankResolventDifference
import RWZ.LowFrequencyAmplitudeOriginZero

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

/-- Actual NIA inverse action, with the exact X=-t reflection. -/
noncomputable def lowFrequencyAmplitudeActualNIAInverse (ell : ℕ) (ν A σ : ℝ)
    (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  lowFrequencyAmplitudeResolvent (lowFrequencyAmplitudeVerticalInteraction ell ν A σ) (fun X => g (-X)) (-t)

noncomputable def lowFrequencyAmplitudeActualNIAForcing (ell : ℕ) (ν A σ t : ℝ) : ℂ :=
  lowFrequencyAmplitudeResolventForcing (lowFrequencyAmplitudeVerticalInteraction ell ν A σ)
    (lowFrequencyAmplitudeVerticalInteraction ell 0 A σ) (-t)

/-- The true series inverse on unit seed is the SAME actual selected
Jost ratio, not a newly assigned canonical family. -/
theorem low_frequency_amplitude_actual_NIA_inverse_unit (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ t : ℝ, 0≤t →
      lowFrequencyAmplitudeActualNIAInverse ell ν A σ (fun _ => 1) t=
        lowFrequencyAmplitudeVerticalE ell ν A σ t := by
  obtain ⟨C,hC,he⟩ := low_frequency_amplitude_actual_vertical_ordered_identification ell hell hA hσ
  filter_upwards [he] with ν hν t ht
  obtain ⟨K,hK,hi⟩ := hν
  dsimp only [lowFrequencyAmplitudeActualNIAInverse]
  rw [low_frequency_amplitude_resolvent_one]
  simpa only [hK] using (hi t ht).symm

theorem low_frequency_amplitude_actual_zero_inverse_unit (ell : ℕ) (A σ t : ℝ) :
    lowFrequencyAmplitudeActualNIAInverse ell 0 A σ (fun _ => 1) t=
      lowFrequencyAmplitudeVerticalZeroRatio ell A σ t := by
  simp only [lowFrequencyAmplitudeActualNIAInverse,low_frequency_amplitude_resolvent_one,
    lowFrequencyAmplitudeVerticalZeroRatio]

/-- The same frequency-independent actual ordered weight supplies the
inverse estimate. Bounded continuity is the functional seed input only. -/
theorem low_frequency_amplitude_actual_NIA_inverse_bound (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ g : ℝ → ℂ, Continuous g → ∀ D : ℝ, 0≤D → (∀ u, ‖g u‖≤D) → ∀ t : ℝ,
        ‖lowFrequencyAmplitudeActualNIAInverse ell ν A σ g t‖≤
          D*Real.exp (ExteriorJost.mass (lowFrequencyAmplitudeVerticalWeight C)) := by
  obtain ⟨C,hC,he⟩ := low_frequency_amplitude_actual_vertical_ordered_identification ell hell hA hσ
  refine ⟨C,hC,he.mono ?_⟩
  intro ν hν g hg D hD hb t
  obtain ⟨K,hK,hi⟩ := hν
  have h := low_frequency_amplitude_resolvent_bound K
    (low_frequency_amplitude_vertical_weight_integrable C) (low_frequency_amplitude_vertical_weight_continuous C)
    (hg.comp continuous_neg) hD (fun X => hb (-X)) (-t)
  simpa only [hK,lowFrequencyAmplitudeActualNIAInverse] using h

/-- Actual (A_nu-A0)E0 is bounded and continuous automatically. No
forcing regularity, norm rate or first jet is a physical caller premise. -/
theorem low_frequency_amplitude_actual_NIA_forcing_control (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∃ D : ℝ, 0<D ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      Continuous (lowFrequencyAmplitudeActualNIAForcing ell ν A σ) ∧
        ∀ t : ℝ, ‖lowFrequencyAmplitudeActualNIAForcing ell ν A σ t‖≤D := by
  obtain ⟨C0,hC0,K0,hK0⟩ := low_frequency_amplitude_zero_ordered_kernel ell hell hA hσ
  obtain ⟨C,hC,he⟩ := low_frequency_amplitude_actual_vertical_ordered_identification ell hell hA hσ
  let D := Real.exp (ExteriorJost.mass (lowFrequencyAmplitudeVerticalWeight C0))*
    (ExteriorJost.mass (lowFrequencyAmplitudeVerticalWeight C0)+ExteriorJost.mass (lowFrequencyAmplitudeVerticalWeight C))
  have hD : 0≤D := mul_nonneg (Real.exp_pos _).le (add_nonneg (ExteriorJost.mass_nonneg _) (ExteriorJost.mass_nonneg _))
  refine ⟨D+1,by linarith,he.mono ?_⟩
  intro ν hν
  obtain ⟨K,hK,hi⟩ := hν
  have h := low_frequency_amplitude_resolvent_forcing_control K K0
    (low_frequency_amplitude_vertical_weight_integrable C) (low_frequency_amplitude_vertical_weight_continuous C)
    (low_frequency_amplitude_vertical_weight_integrable C0) (low_frequency_amplitude_vertical_weight_continuous C0)
  rw [hK,hK0] at h
  exact ⟨h.1.comp continuous_neg,fun t => (h.2 (-t)).trans (by dsimp [D]; linarith)⟩

/-- Exact SAME-family inverse identity. It uses the actual kernels and
actual zero ratio, with no desired forcing/parameter asymptotic supplied. -/
theorem low_frequency_amplitude_actual_NIA_inverse_difference (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ t : ℝ, 0≤t →
      lowFrequencyAmplitudeVerticalE ell ν A σ t-lowFrequencyAmplitudeVerticalZeroRatio ell A σ t=
        -lowFrequencyAmplitudeActualNIAInverse ell ν A σ (lowFrequencyAmplitudeActualNIAForcing ell ν A σ) t := by
  obtain ⟨C0,hC0,K0,hK0⟩ := low_frequency_amplitude_zero_ordered_kernel ell hell hA hσ
  obtain ⟨C,hC,he⟩ := low_frequency_amplitude_actual_vertical_ordered_identification ell hell hA hσ
  filter_upwards [he] with ν hν t ht
  obtain ⟨K,hK,hi⟩ := hν
  have h := congrFun (low_frequency_amplitude_resolvent_unit_difference K K0
    (low_frequency_amplitude_vertical_weight_integrable C) (low_frequency_amplitude_vertical_weight_continuous C)
    (low_frequency_amplitude_vertical_weight_integrable C0) (low_frequency_amplitude_vertical_weight_continuous C0)) (-t)
  rw [hK,hK0] at h
  rw [hi t ht]
  simpa only [hK,lowFrequencyAmplitudeVerticalZeroRatio,lowFrequencyAmplitudeActualNIAInverse,
    lowFrequencyAmplitudeActualNIAForcing,neg_neg] using h

end RWZ
