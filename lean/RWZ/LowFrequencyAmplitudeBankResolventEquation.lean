import RWZ.LowFrequencyAmplitudeBankResolventForcing

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_resolvent_reflected_L1 {w f : ℝ → ℂ}
    (ell : ℕ) (ν A σ : ℝ) (K : LowFrequencyAmplitudeOrderedKernel w)
    (hK : K.kernel=lowFrequencyAmplitudeVerticalInteraction ell ν A σ) (hw : Integrable w)
    (hf : Continuous f) {D : ℝ} (hD : 0≤D) (hb : ∀ X, ‖f X‖≤D) {t : ℝ} (ht : 0≤t) :
    IntegrableOn (fun u => lowFrequencyAmplitudeVerticalKernel ell ν A σ t u*
      lowFrequencyAmplitudeVerticalR ell ν A σ u*f (-u)) (Ioi t) := by
  have hi := (low_frequency_amplitude_ordered_operator K hw hf hD hb).1 (-t) |>.1
  have hn := ((Measure.measurePreserving_neg volume).integrable_comp hi.aestronglyMeasurable).mpr hi
  have hn' : Integrable (fun u : ℝ => -lowFrequencyAmplitudeVerticalKernel ell ν A σ t u*
      lowFrequencyAmplitudeVerticalR ell ν A σ u*f (-u)) := by
    simpa only [Function.comp_def,hK,lowFrequencyAmplitudeVerticalInteraction,neg_neg,max_eq_left ht] using hn
  have hp : Integrable (fun u : ℝ => lowFrequencyAmplitudeVerticalKernel ell ν A σ t u*
      lowFrequencyAmplitudeVerticalR ell ν A σ u*f (-u)) := by
    apply hn'.neg.congr
    exact Eventually.of_forall (fun u => by dsimp only [Pi.neg_apply]; ring)
  exact hp.integrableOn

/-- Actual inverse action solves the inhomogeneous TRUE physical-ray
equation with genuine Bochner integral and a uniform series norm bound.
Only bounded continuity of the supplied source is a functional premise. -/
theorem low_frequency_amplitude_actual_NIA_inverse_equation (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ g : ℝ → ℂ, Continuous g → ∀ D : ℝ, 0≤D → (∀ u, ‖g u‖≤D) →
      Continuous (lowFrequencyAmplitudeActualNIAInverse ell ν A σ g) ∧ ∀ t : ℝ, 0≤t →
        IntegrableOn (fun u => lowFrequencyAmplitudeVerticalKernel ell ν A σ t u*lowFrequencyAmplitudeVerticalR ell ν A σ u*
          lowFrequencyAmplitudeActualNIAInverse ell ν A σ g u) (Ioi t) ∧
        lowFrequencyAmplitudeActualNIAInverse ell ν A σ g t=g t-
          ∫ u in Ioi t, lowFrequencyAmplitudeVerticalKernel ell ν A σ t u*lowFrequencyAmplitudeVerticalR ell ν A σ u*
            lowFrequencyAmplitudeActualNIAInverse ell ν A σ g u := by
  obtain ⟨C,hC,he⟩ := low_frequency_amplitude_actual_vertical_ordered_identification ell hell hA hσ
  filter_upwards [he] with ν hν g hg D hD hb
  obtain ⟨K,hK,hi⟩ := hν
  have hw := low_frequency_amplitude_vertical_weight_integrable C
  have hc := low_frequency_amplitude_vertical_weight_continuous C
  let G := fun X : ℝ => g (-X)
  have hG : Continuous G := hg.comp continuous_neg
  have hGb (X : ℝ) : ‖G X‖≤D := hb (-X)
  have hS := low_frequency_amplitude_resolvent_continuous K hw hc hG hD hGb
  have hSb := low_frequency_amplitude_resolvent_bound K hw hc hG hD hGb
  refine ⟨by simpa only [hK,lowFrequencyAmplitudeActualNIAInverse,G] using hS.comp continuous_neg,fun t ht => ?_⟩
  have hL1 := low_frequency_amplitude_resolvent_reflected_L1 ell ν A σ K hK hw hS
    (mul_nonneg hD (Real.exp_pos _).le) hSb ht
  have heq := low_frequency_amplitude_resolvent_equation K hw hc hG hD hGb (-t)
  have hr := low_frequency_amplitude_resolvent_reflection ell ν A σ
    (lowFrequencyAmplitudeActualNIAInverse ell ν A σ g) ht
  rw [hK] at heq
  simp only [lowFrequencyAmplitudeActualNIAInverse,neg_neg] at hr
  rw [hr] at heq
  refine ⟨by simpa only [hK,lowFrequencyAmplitudeActualNIAInverse,G] using hL1,?_⟩
  simpa only [G,neg_neg,lowFrequencyAmplitudeActualNIAInverse,sub_eq_add_neg] using heq

end RWZ
