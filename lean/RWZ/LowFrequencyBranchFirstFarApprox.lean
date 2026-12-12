import RWZ.LowFrequencyBranchFirstFarUnit

namespace RWZ.LowFrequencyBranchFirst.Far
open Set Filter MeasureTheory ExteriorJost
open scoped Topology

noncomputable def fullErrorIntegrand (ell : ℕ) (ν A σ t u : ℝ) : ℂ :=
  lowFrequencyAmplitudeVerticalKernel ell ν A σ t u*lowFrequencyAmplitudeVerticalR ell ν A σ u*
    lowFrequencyAmplitudeVerticalE ell ν A σ u-
      freeRayKernel ell (-(ν:ℂ)) A σ t u*lowFrequencyAmplitudeVerticalR ell ν A σ u

theorem actual_full_error_decomposition (ell : ℕ) (ν A σ t u : ℝ) :
    fullErrorIntegrand ell ν A σ t u=actualErrorIntegrand ell ν A σ t u+unitErrorIntegrand ell ν A σ t u := by
  unfold fullErrorIntegrand actualErrorIntegrand unitErrorIntegrand
  ring

theorem actual_full_error_integrable (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ t T : ℝ, 0 ≤ t → t ≤ T →
      IntegrableOn (fullErrorIntegrand ell ν A σ t) (Ioi T) := by
  obtain ⟨C0,C1,L,hC0,hC1,hL,he⟩ := actual_infinite_tail_error ell hell hA hσ
  obtain ⟨C2,L2,hC2,hL2,hu⟩ := actual_unit_tail_error ell hell hA hσ
  filter_upwards [he,hu] with ν hk hj
  intro t T ht htT
  have hi := (hk t T ht htT).1.add (hj t T ht htT).1
  apply hi.congr
  exact Eventually.of_forall (fun u => (actual_full_error_decomposition ell ν A σ t u).symm)

/-- Both literal tail integrals exist. This prevents replacing a
nonintegrable physical tail by a totalized assigned value. -/
theorem actual_model_tail_integrable (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ t T : ℝ, 0 ≤ t → t ≤ T →
      IntegrableOn (fun u : ℝ => lowFrequencyAmplitudeVerticalKernel ell ν A σ t u*
        lowFrequencyAmplitudeVerticalR ell ν A σ u*lowFrequencyAmplitudeVerticalE ell ν A σ u) (Ioi T) ∧
      IntegrableOn (fun u : ℝ => freeRayKernel ell (-(ν:ℂ)) A σ t u*
        lowFrequencyAmplitudeVerticalR ell ν A σ u) (Ioi T) := by
  filter_upwards [actual_full_error_integrable ell hell hA hσ,
    low_frequency_amplitude_actual_vertical_comparison_integrable ell hell hA hσ] with ν herror htrue
  intro t T ht htT
  have hi := (htrue t ht).mono_set (Ioi_subset_Ioi htT)
  refine ⟨hi,?_⟩
  have he := hi.sub (herror t T ht htT)
  apply he.congr
  exact Eventually.of_forall (fun u => by dsimp only [Pi.sub_apply,fullErrorIntegrand];ring)

theorem actual_matched_full_error_tendsto (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun R : ℝ => R^3*‖∫ u : ℝ in Ioi (R^2),fullErrorIntegrand ell (1/R^3) A σ t u‖) atTop (𝓝 0) := by
  have hk := actual_matched_far_error_tendsto ell hell hA hσ ht
  have hu := actual_matched_unit_error_tendsto ell hell hA hσ ht
  obtain ⟨C0,C1,L,hC0,hC1,hL,he⟩ := actual_infinite_tail_error ell hell hA hσ
  obtain ⟨C2,L2,hC2,hL2,hj⟩ := actual_unit_tail_error ell hell hA hσ
  have hb : ∀ᶠ R : ℝ in atTop, 0 ≤ R^3*‖∫ u : ℝ in Ioi (R^2),fullErrorIntegrand ell (1/R^3) A σ t u‖ ∧
      R^3*‖∫ u : ℝ in Ioi (R^2),fullErrorIntegrand ell (1/R^3) A σ t u‖ ≤
        R^3*‖∫ u : ℝ in Ioi (R^2),actualErrorIntegrand ell (1/R^3) A σ t u‖+
          R^3*‖∫ u : ℝ in Ioi (R^2),unitErrorIntegrand ell (1/R^3) A σ t u‖ := by
    filter_upwards [eventually_ge_atTop (1:ℝ),cubic_frequency_tendsto.eventually he,
      cubic_frequency_tendsto.eventually hj,
      (tendsto_pow_atTop (by norm_num : 2≠0)).eventually (eventually_ge_atTop t)] with R hR hK hU htR
    constructor
    · positivity
    · have hide : (∫ u : ℝ in Ioi (R^2),fullErrorIntegrand ell (1/R^3) A σ t u)=
          (∫ u : ℝ in Ioi (R^2),actualErrorIntegrand ell (1/R^3) A σ t u)+
          (∫ u : ℝ in Ioi (R^2),unitErrorIntegrand ell (1/R^3) A σ t u) := by
        simp_rw [actual_full_error_decomposition]
        exact MeasureTheory.integral_add (hK t (R^2) ht htR).1 (hU t (R^2) ht htR).1
      rw [hide,←mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
  exact squeeze_zero' (hb.mono (fun _ h => h.1)) (hb.mono (fun _ h => h.2)) (by simpa only [add_zero] using hk.add hu)

/-- Actual physical far-tail replacement by the FREE-equation term on
the SAME radial curve, including both original ordinary tail integrals.
Only this far comparison is closed; the shared first remainder and q_N
coefficient still require the near-region and free-path matching proofs. -/
theorem actual_matched_far_model_tendsto (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun R : ℝ => R^3*‖(∫ u : ℝ in Ioi (R^2),
      lowFrequencyAmplitudeVerticalKernel ell (1/R^3) A σ t u*lowFrequencyAmplitudeVerticalR ell (1/R^3) A σ u*
        lowFrequencyAmplitudeVerticalE ell (1/R^3) A σ u)-
      ∫ u : ℝ in Ioi (R^2),freeRayKernel ell (-(1/R^3:ℝ):ℂ) A σ t u*
        lowFrequencyAmplitudeVerticalR ell (1/R^3) A σ u‖) atTop (𝓝 0) := by
  apply (actual_matched_full_error_tendsto ell hell hA hσ ht).congr'
  filter_upwards [cubic_frequency_tendsto.eventually (actual_model_tail_integrable ell hell hA hσ),
    (tendsto_pow_atTop (by norm_num : 2≠0)).eventually (eventually_ge_atTop t)] with R hdata htR
  congr 2
  rw [←MeasureTheory.integral_sub (hdata t (R^2) ht htR).1 (hdata t (R^2) ht htR).2]
  rfl

end RWZ.LowFrequencyBranchFirst.Far
