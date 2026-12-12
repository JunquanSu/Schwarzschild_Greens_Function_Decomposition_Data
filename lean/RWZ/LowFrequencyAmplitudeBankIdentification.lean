import RWZ.LowFrequencyAmplitudeBankEquation

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_bank_interaction_dictionary (ell : ℕ) (s : ℂ) (A σ X u : ℝ) :
    lowFrequencyAmplitudeAngularInteraction ell s A σ X u=
      -lowFrequencyAmplitudeAngularKernel ell s A σ (max (-X) 0) (-u)*
        lowFrequencyAmplitudeAngularR ell s A σ (-u) := by
  dsimp [lowFrequencyAmplitudeAngularInteraction,lowFrequencyAmplitudeAngularPathKernel,lowFrequencyAmplitudeAngularR]
  ring

theorem low_frequency_amplitude_bank_interaction_integral (ell : ℕ) (s : ℂ) (A σ : ℝ)
    (f : ℝ → ℂ) (X : ℝ) :
    (∫ u, lowFrequencyAmplitudeAngularInteraction ell s A σ X u*f (max (-u) 0))=
      -(∫ u in Ioi (max (-X) 0), lowFrequencyAmplitudeAngularKernel ell s A σ (max (-X) 0) u*
        lowFrequencyAmplitudeAngularR ell s A σ u*f u) := by
  simp_rw [low_frequency_amplitude_bank_interaction_dictionary]
  have hn := integral_neg_eq_self (fun u : ℝ => -lowFrequencyAmplitudeAngularKernel ell s A σ (max (-X) 0) u*
    lowFrequencyAmplitudeAngularR ell s A σ u*f (max u 0)) volume
  simp only [neg_neg] at hn
  rw [hn]
  have hr : (∫ u in Ioi (max (-X) 0), -lowFrequencyAmplitudeAngularKernel ell s A σ (max (-X) 0) u*
      lowFrequencyAmplitudeAngularR ell s A σ u*f (max u 0))=
      ∫ u, -lowFrequencyAmplitudeAngularKernel ell s A σ (max (-X) 0) u*
        lowFrequencyAmplitudeAngularR ell s A σ u*f (max u 0) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
      rw [low_frequency_amplitude_angular_kernel_zero ell s A σ (le_of_not_gt hu)]; simp)
  rw [←hr,←integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [max_eq_left ((le_max_right (-X) 0).trans (show max (-X) 0<u from hu).le)]
  ring

/-- SAME actual UP comparison ratio equals the constructed factorial
ordered series on every compatible bank angle. No amplitude/uniform-bound
or Volterra/matching premise is supplied by the physical caller. -/
theorem low_frequency_amplitude_bank_actual_ordered_identification (ell : ℕ) (hell : 2≤ell) (A : ℝ) (hA : 0<A) :
    ∃ C : ℝ, 0<C ∧ LowFrequencyAmplitudeBankEventually (fun s =>
      ∀ σ : ℝ, (σ=1 ∨ σ= -1) → 0≤(damping s σ).re →
        ∃ K : LowFrequencyAmplitudeOrderedKernel (lowFrequencyAmplitudeVerticalWeight C),
          K.kernel=lowFrequencyAmplitudeAngularInteraction ell s A σ ∧
          ∀ t : ℝ, 0≤t → lowFrequencyAmplitudeAngularE ell s A σ t=
            lowFrequencyAmplitudeOrderedEnvelope K.kernel (-t)) := by
  obtain ⟨C,hC,heK⟩ := low_frequency_amplitude_bank_actual_ordered_kernel ell A hA
  have he := low_frequency_amplitude_bank_window_and heK
    (low_frequency_amplitude_bank_window_and (low_frequency_amplitude_bank_actual_state_regular ell hell A hA)
      (low_frequency_amplitude_bank_window_and (low_frequency_amplitude_bank_actual_fixed_bounds ell hell A hA)
        (low_frequency_amplitude_bank_actual_volterra_equation ell hell A hA)))
  refine ⟨C,hC,he.mono ?_⟩
  intro ν hν s hsn σ hσ hd
  have hp := hν s hsn
  obtain ⟨K,hK⟩ := hp.1 σ hσ hd
  have hreg := hp.2.1 σ hσ hd
  obtain ⟨CE,CM,hCE,hCM,hEb,hMb⟩ := hp.2.2.1 σ hσ hd
  have hve := hp.2.2.2 σ hσ hd
  refine ⟨K,hK,?_⟩
  let f := fun X : ℝ => lowFrequencyAmplitudeAngularE ell s A σ (max (-X) 0)
  let g := lowFrequencyAmplitudeOrderedEnvelope K.kernel
  have hw := low_frequency_amplitude_vertical_weight_integrable C
  have hc := low_frequency_amplitude_vertical_weight_continuous C
  have hfc : Continuous f := hreg.1.comp continuous_neg
  have hgc : Continuous g := low_frequency_amplitude_ordered_envelope_continuous K hw hc
  let D := Real.exp (ExteriorJost.mass (lowFrequencyAmplitudeVerticalWeight C))
  have hD : 0<D := Real.exp_pos _
  have hfb (X : ℝ) : ‖f X‖ ≤ CE := hEb _ (le_max_right _ _)
  have hgb (X : ℝ) : ‖g X‖ ≤ D := low_frequency_amplitude_ordered_envelope_bound K hw hc X
  have hfe (X : ℝ) : f X=1+∫ u, K.kernel X u*f u := by
    rw [hK]
    change lowFrequencyAmplitudeAngularE ell s A σ (max (-X) 0)=1+
      ∫ u, lowFrequencyAmplitudeAngularInteraction ell s A σ X u*
        lowFrequencyAmplitudeAngularE ell s A σ (max (-u) 0)
    rw [low_frequency_amplitude_bank_interaction_integral]
    exact hve _ (le_max_right _ _)
  have hge (X : ℝ) : g X=1+∫ u, K.kernel X u*g u := low_frequency_amplitude_ordered_equation K hw hc X
  have hdif : ∀ X, f X-g X=∫ u, K.kernel X u*(f u-g u) := by
    intro X
    have hfi := (low_frequency_amplitude_ordered_operator K hw hfc hCE.le hfb).1 X |>.1
    have hgi := (low_frequency_amplitude_ordered_operator K hw hgc hD.le hgb).1 X |>.1
    rw [hfe X,hge X]
    simp_rw [mul_sub]
    rw [integral_sub hfi hgi]
    ring
  have hz := low_frequency_amplitude_ordered_homogeneous_unique K hw hc (hfc.sub hgc)
    (show 0≤CE+D by positivity) (fun X => (norm_sub_le _ _).trans (add_le_add (hfb X) (hgb X))) hdif
  intro t ht
  have heq := sub_eq_zero.mp (congrFun hz (-t))
  simpa only [f,g,neg_neg,max_eq_left ht] using heq

theorem low_frequency_amplitude_bank_actual_uniform_bound (ell : ℕ) (hell : 2≤ell) (A : ℝ) (hA : 0<A) :
    ∃ D : ℝ, 0<D ∧ LowFrequencyAmplitudeBankEventually (fun s =>
      ∀ σ : ℝ, (σ=1 ∨ σ= -1) → 0≤(damping s σ).re →
        ∀ t : ℝ, 0≤t → ‖lowFrequencyAmplitudeAngularE ell s A σ t‖ ≤ D) := by
  obtain ⟨C,hC,he⟩ := low_frequency_amplitude_bank_actual_ordered_identification ell hell A hA
  refine ⟨Real.exp (ExteriorJost.mass (lowFrequencyAmplitudeVerticalWeight C)),Real.exp_pos _,he.mono ?_⟩
  intro ν hν s hsn σ hσ hd t ht
  obtain ⟨K,hK,hi⟩ := hν s hsn σ hσ hd
  rw [hi t ht]
  exact low_frequency_amplitude_ordered_envelope_bound K
    (low_frequency_amplitude_vertical_weight_integrable C) (low_frequency_amplitude_vertical_weight_continuous C) (-t)

end RWZ
