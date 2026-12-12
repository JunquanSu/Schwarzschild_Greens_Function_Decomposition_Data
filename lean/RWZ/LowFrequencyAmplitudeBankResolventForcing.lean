import RWZ.LowFrequencyAmplitudeBankResolventActual

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_resolvent_reflection (ell : ℕ) (ν A σ : ℝ)
    (g : ℝ → ℂ) {t : ℝ} (ht : 0≤t) :
    (∫ u, lowFrequencyAmplitudeVerticalInteraction ell ν A σ (-t) u*g (-u))=
      -(∫ u in Ioi t, lowFrequencyAmplitudeVerticalKernel ell ν A σ t u*
        lowFrequencyAmplitudeVerticalR ell ν A σ u*g u) := by
  simp only [lowFrequencyAmplitudeVerticalInteraction,neg_neg,max_eq_left ht]
  have hn := integral_neg_eq_self (fun u : ℝ => -lowFrequencyAmplitudeVerticalKernel ell ν A σ t u*
    lowFrequencyAmplitudeVerticalR ell ν A σ u*g u) volume
  simp only [neg_neg] at hn
  rw [hn]
  have hr : (∫ u in Ioi t, -lowFrequencyAmplitudeVerticalKernel ell ν A σ t u*
      lowFrequencyAmplitudeVerticalR ell ν A σ u*g u)=
      ∫ u, -lowFrequencyAmplitudeVerticalKernel ell ν A σ t u*lowFrequencyAmplitudeVerticalR ell ν A σ u*g u :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
      rw [low_frequency_amplitude_vertical_kernel_zero ell ν A σ (le_of_not_gt hu)]; simp)
  rw [←hr,←integral_neg]
  congr 1
  funext u
  ring

/-- Both true unbounded forcing tails are genuinely Bochner L1. The
proof pulls back the derived ordered majorant under u->-u; no tail-L1
assumption, finite-part convention or assigned nonintegrable integral. -/
theorem low_frequency_amplitude_resolvent_actual_tail_integrable {w w0 : ℝ → ℂ}
    (ell : ℕ) (ν A σ : ℝ) (K : LowFrequencyAmplitudeOrderedKernel w) (K0 : LowFrequencyAmplitudeOrderedKernel w0)
    (hK : K.kernel=lowFrequencyAmplitudeVerticalInteraction ell ν A σ)
    (hK0 : K0.kernel=lowFrequencyAmplitudeVerticalInteraction ell 0 A σ)
    (hw : Integrable w) (hw0 : Integrable w0) (hc0 : Continuous w0) {t : ℝ} (ht : 0≤t) :
    IntegrableOn (fun u => lowFrequencyAmplitudeVerticalKernel ell ν A σ t u*
      lowFrequencyAmplitudeVerticalR ell ν A σ u*lowFrequencyAmplitudeVerticalZeroRatio ell A σ u) (Ioi t) := by
  have hg := low_frequency_amplitude_ordered_envelope_continuous K0 hw0 hc0
  have hb := low_frequency_amplitude_ordered_envelope_bound K0 hw0 hc0
  have hi := (low_frequency_amplitude_ordered_operator K hw hg (Real.exp_pos _).le hb).1 (-t) |>.1
  have hn := ((Measure.measurePreserving_neg volume).integrable_comp hi.aestronglyMeasurable).mpr hi
  have hn' : Integrable (fun u : ℝ => -lowFrequencyAmplitudeVerticalKernel ell ν A σ t u*
      lowFrequencyAmplitudeVerticalR ell ν A σ u*lowFrequencyAmplitudeVerticalZeroRatio ell A σ u) := by
    simpa only [Function.comp_def,hK,hK0,lowFrequencyAmplitudeVerticalInteraction,neg_neg,
      max_eq_left ht,lowFrequencyAmplitudeVerticalZeroRatio] using hn
  have hp : Integrable (fun u : ℝ => lowFrequencyAmplitudeVerticalKernel ell ν A σ t u*
      lowFrequencyAmplitudeVerticalR ell ν A σ u*lowFrequencyAmplitudeVerticalZeroRatio ell A σ u) := by
    apply hn'.neg.congr
    exact Eventually.of_forall (fun u => by dsimp only [Pi.neg_apply]; ring)
  exact hp.integrableOn

theorem low_frequency_amplitude_actual_NIA_forcing_dictionary (ell : ℕ) (ν A σ : ℝ) {t : ℝ} (ht : 0≤t) :
    lowFrequencyAmplitudeActualNIAForcing ell ν A σ t=
      (∫ u in Ioi t, lowFrequencyAmplitudeVerticalKernel ell ν A σ t u*lowFrequencyAmplitudeVerticalR ell ν A σ u*
        lowFrequencyAmplitudeVerticalZeroRatio ell A σ u)-
      ∫ u in Ioi t, lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*lowFrequencyAmplitudeVerticalR ell 0 A σ u*
        lowFrequencyAmplitudeVerticalZeroRatio ell A σ u := by
  have he (μ : ℝ) : (∫ u, lowFrequencyAmplitudeVerticalInteraction ell μ A σ (-t) u*
      lowFrequencyAmplitudeOrderedEnvelope (lowFrequencyAmplitudeVerticalInteraction ell 0 A σ) u)=
      -(∫ u in Ioi t, lowFrequencyAmplitudeVerticalKernel ell μ A σ t u*lowFrequencyAmplitudeVerticalR ell μ A σ u*
        lowFrequencyAmplitudeVerticalZeroRatio ell A σ u) := by
    simpa only [lowFrequencyAmplitudeVerticalZeroRatio,neg_neg] using
      low_frequency_amplitude_resolvent_reflection ell μ A σ (lowFrequencyAmplitudeVerticalZeroRatio ell A σ) ht
  dsimp only [lowFrequencyAmplitudeActualNIAForcing,lowFrequencyAmplitudeResolventForcing]
  rw [he 0,he ν]
  ring

theorem low_frequency_amplitude_actual_NIA_forcing_L1 (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ t : ℝ, 0≤t →
      IntegrableOn (fun u => lowFrequencyAmplitudeVerticalKernel ell ν A σ t u*lowFrequencyAmplitudeVerticalR ell ν A σ u*
        lowFrequencyAmplitudeVerticalZeroRatio ell A σ u) (Ioi t) ∧
      IntegrableOn (fun u => lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*lowFrequencyAmplitudeVerticalR ell 0 A σ u*
        lowFrequencyAmplitudeVerticalZeroRatio ell A σ u) (Ioi t) := by
  obtain ⟨C0,hC0,K0,hK0⟩ := low_frequency_amplitude_zero_ordered_kernel ell hell hA hσ
  obtain ⟨C,hC,he⟩ := low_frequency_amplitude_actual_vertical_ordered_identification ell hell hA hσ
  filter_upwards [he] with ν hν t ht
  obtain ⟨K,hK,hi⟩ := hν
  exact ⟨low_frequency_amplitude_resolvent_actual_tail_integrable ell ν A σ K K0 hK hK0
    (low_frequency_amplitude_vertical_weight_integrable C) (low_frequency_amplitude_vertical_weight_integrable C0)
    (low_frequency_amplitude_vertical_weight_continuous C0) ht,
    low_frequency_amplitude_resolvent_actual_tail_integrable ell 0 A σ K0 K0 hK0 hK0
    (low_frequency_amplitude_vertical_weight_integrable C0) (low_frequency_amplitude_vertical_weight_integrable C0)
    (low_frequency_amplitude_vertical_weight_continuous C0) ht⟩

end RWZ
