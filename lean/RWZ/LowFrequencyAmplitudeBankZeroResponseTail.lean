import RWZ.LowFrequencyAmplitudeBankZeroResponseInverse
import RWZ.LowFrequencyAmplitudeBankZeroResponseLocality

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_zero_response_reflection (ell : ℕ) (A σ : ℝ)
    (g : ℝ → ℂ) {t : ℝ} (ht : 0≤t) :
    (∫ u,lowFrequencyAmplitudeZeroResponseInteraction ell A σ (-t) u*g (-u))=
      -(∫ u in Ioi t,lowFrequencyAmplitudeZeroResponseKernel ell A σ t u*g u) := by
  simp only [lowFrequencyAmplitudeZeroResponseInteraction,neg_neg,max_eq_left ht]
  have hn := integral_neg_eq_self
    (fun u : ℝ => -lowFrequencyAmplitudeZeroResponseKernel ell A σ t u*g u) volume
  simp only [neg_neg] at hn
  rw [hn]
  have hr : (∫ u in Ioi t,-lowFrequencyAmplitudeZeroResponseKernel ell A σ t u*g u)=
      ∫ u,-lowFrequencyAmplitudeZeroResponseKernel ell A σ t u*g u :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
      rw [low_frequency_amplitude_zero_response_kernel_zero ell A σ (le_of_not_gt hu)];simp)
  rw [←hr,←integral_neg]
  congr 1
  funext u
  ring

/-- The actual constructed zero-frequency inverse, with a genuine
ordinary infinite static-response tail. Only the continuous seed and its
logarithmic envelope are functional inputs; the physical column, L1 and
its identification to the frozen series inverse are proved internally. -/
theorem low_frequency_amplitude_actual_zero_response_tail (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1)
    {g : ℝ → ℂ} {B : ℝ} (hB : 0≤B) (hg : Continuous g)
    (hb : ∀ u,‖g u‖≤B*lowFrequencyAmplitudeResolventLogWeight u)
    {t : ℝ} (ht : 0≤t) :
    IntegrableOn (fun u => lowFrequencyAmplitudeZeroResponseKernel ell A σ t u*g u) (Ioi t) ∧
      lowFrequencyAmplitudeActualNIAInverse ell 0 A σ g t=
        g t-∫ u in Ioi t,lowFrequencyAmplitudeZeroResponseKernel ell A σ t u*g u := by
  have hi := low_frequency_amplitude_actual_zero_response_series_integral ell hell hA hσ hB hg hb t
  have hn := ((Measure.measurePreserving_neg volume).integrable_comp hi.1.aestronglyMeasurable).mpr hi.1
  have hn' : Integrable (fun u : ℝ => -lowFrequencyAmplitudeZeroResponseKernel ell A σ t u*g u) := by
    simpa only [Function.comp_def,lowFrequencyAmplitudeZeroResponseInteraction,neg_neg,
      max_eq_left ht] using hn
  have hp : Integrable (fun u : ℝ => lowFrequencyAmplitudeZeroResponseKernel ell A σ t u*g u) := by
    apply hn'.neg.congr
    exact Eventually.of_forall (fun u => by dsimp only [Pi.neg_apply];ring)
  refine ⟨hp.integrableOn,?_⟩
  rw [hi.2,low_frequency_amplitude_zero_response_reflection ell A σ g ht]
  ring

end RWZ
