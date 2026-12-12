import RWZ.LowFrequencyAmplitudeVerticalWeight

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_vertical_interaction_integral (ell : ℕ) (ν A σ : ℝ)
    (f : ℝ → ℂ) (X : ℝ) :
    (∫ u, lowFrequencyAmplitudeVerticalInteraction ell ν A σ X u*f (max (-u) 0)) =
      -(∫ u in Ioi (max (-X) 0), lowFrequencyAmplitudeVerticalKernel ell ν A σ (max (-X) 0) u*
        lowFrequencyAmplitudeVerticalR ell ν A σ u*f u) := by
  have hn := integral_neg_eq_self (fun u : ℝ =>
    -lowFrequencyAmplitudeVerticalKernel ell ν A σ (max (-X) 0) u*
      lowFrequencyAmplitudeVerticalR ell ν A σ u*f (max u 0)) volume
  simp only [neg_neg] at hn
  change (∫ u, -lowFrequencyAmplitudeVerticalKernel ell ν A σ (max (-X) 0) (-u)*
    lowFrequencyAmplitudeVerticalR ell ν A σ (-u)*f (max (-u) 0)) = _
  rw [hn]
  have hr : (∫ u in Ioi (max (-X) 0),
      -lowFrequencyAmplitudeVerticalKernel ell ν A σ (max (-X) 0) u*
        lowFrequencyAmplitudeVerticalR ell ν A σ u*f (max u 0)) =
      ∫ u, -lowFrequencyAmplitudeVerticalKernel ell ν A σ (max (-X) 0) u*
        lowFrequencyAmplitudeVerticalR ell ν A σ u*f (max u 0) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
      rw [low_frequency_amplitude_vertical_kernel_zero ell ν A σ (le_of_not_gt hu)]; simp)
  rw [←hr,←integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [max_eq_left ((le_max_right (-X) 0).trans hu.le)]
  ring

/-- Actual both-bank Jost identification with the constructed ordered series.
No amplitude or matching limit is assumed. The same C works for every
sufficiently small positive frequency and every point of the ray. -/
theorem low_frequency_amplitude_actual_vertical_ordered_identification (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∃ K : LowFrequencyAmplitudeOrderedKernel (lowFrequencyAmplitudeVerticalWeight C),
        K.kernel = lowFrequencyAmplitudeVerticalInteraction ell ν A σ ∧
        ∀ t : ℝ, 0 ≤ t → lowFrequencyAmplitudeVerticalE ell ν A σ t =
          lowFrequencyAmplitudeOrderedEnvelope K.kernel (-t) := by
  obtain ⟨C,hC,he⟩ := low_frequency_amplitude_actual_vertical_ordered_kernel ell hell hA hσ
  refine ⟨C,hC,?_⟩
  filter_upwards [he,low_frequency_amplitude_actual_vertical_regular ell hell hA hσ,
    low_frequency_amplitude_actual_vertical_bounds ell hell hA hσ,
    low_frequency_amplitude_actual_vertical_volterra_equation ell hell hA hσ]
    with ν hK hreg hb hve
  obtain ⟨K,hK⟩ := hK
  refine ⟨K,hK,?_⟩
  let f := fun X : ℝ => lowFrequencyAmplitudeVerticalE ell ν A σ (max (-X) 0)
  let g := lowFrequencyAmplitudeOrderedEnvelope K.kernel
  have hw := low_frequency_amplitude_vertical_weight_integrable C
  have hc := low_frequency_amplitude_vertical_weight_continuous C
  have hfc : Continuous f := hreg.1.comp (continuous_neg.max continuous_const)
  have hgc : Continuous g := low_frequency_amplitude_ordered_envelope_continuous K hw hc
  obtain ⟨CE,CM,hCE,hCM,hEb,hMb⟩ := hb
  let D := Real.exp (ExteriorJost.mass (lowFrequencyAmplitudeVerticalWeight C))
  have hD : 0 < D := Real.exp_pos _
  have hfb (X : ℝ) : ‖f X‖ ≤ CE := hEb _ (le_max_right _ _)
  have hgb (X : ℝ) : ‖g X‖ ≤ D := low_frequency_amplitude_ordered_envelope_bound K hw hc X
  have hfe (X : ℝ) : f X = 1+∫ u, K.kernel X u*f u := by
    rw [hK]
    change lowFrequencyAmplitudeVerticalE ell ν A σ (max (-X) 0) = 1+∫ u,
      lowFrequencyAmplitudeVerticalInteraction ell ν A σ X u*
        lowFrequencyAmplitudeVerticalE ell ν A σ (max (-u) 0)
    rw [low_frequency_amplitude_vertical_interaction_integral]
    exact hve _ (le_max_right _ _)
  have hge (X : ℝ) : g X = 1+∫ u, K.kernel X u*g u :=
    low_frequency_amplitude_ordered_equation K hw hc X
  have hdif : ∀ X, f X-g X = ∫ u, K.kernel X u*(f u-g u) := by
    intro X
    have hfi := (low_frequency_amplitude_ordered_operator K hw hfc hCE.le hfb).1 X |>.1
    have hgi := (low_frequency_amplitude_ordered_operator K hw hgc hD.le hgb).1 X |>.1
    rw [hfe X,hge X]
    simp_rw [mul_sub]
    rw [integral_sub hfi hgi]
    ring
  have hz := low_frequency_amplitude_ordered_homogeneous_unique K hw hc (hfc.sub hgc)
    (show 0 ≤ CE+D by positivity)
    (fun X => (norm_sub_le _ _).trans (add_le_add (hfb X) (hgb X))) hdif
  intro t ht
  have heq := sub_eq_zero.mp (congrFun hz (-t))
  simpa only [f,g,neg_neg,max_eq_left ht] using heq

/-- Frequency-uniform bound for the SAME actual UP comparison ratio on
either genuine NIA bank, with no desired leading amplitude premise. -/
theorem low_frequency_amplitude_actual_vertical_uniform_bound (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ t : ℝ, 0 ≤ t → ‖lowFrequencyAmplitudeVerticalE ell ν A σ t‖ ≤ D := by
  obtain ⟨C,hC,he⟩ := low_frequency_amplitude_actual_vertical_ordered_identification ell hell hA hσ
  refine ⟨Real.exp (ExteriorJost.mass (lowFrequencyAmplitudeVerticalWeight C)),Real.exp_pos _,he.mono ?_⟩
  intro ν hν t ht
  obtain ⟨K,hK,hi⟩ := hν
  rw [hi t ht]
  exact low_frequency_amplitude_ordered_envelope_bound K
    (low_frequency_amplitude_vertical_weight_integrable C)
    (low_frequency_amplitude_vertical_weight_continuous C) (-t)

end RWZ
