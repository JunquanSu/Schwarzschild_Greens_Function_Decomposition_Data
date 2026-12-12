import RWZ.LowFrequencyBranchFirstFreeTail

namespace RWZ.LowFrequencyBranchFirst.FreePath
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

noncomputable def forcingDensity (ell : ℕ) (ν A σ u : ℝ) : ℂ :=
  ((-(ν:ℂ))*speed σ*lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ u)))*
    ((-(ν:ℂ))*SphericalVolterraPrimitive.forcing ell (-(ν:ℂ)*exteriorAnalyticRho (exteriorRayPoint A 0 σ u)))

theorem actual_forcing_density_identity (ell : ℕ) (hell : 2 ≤ ell) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ σ : ℝ, (σ=1 ∨ σ= -1) → ∀ t u : ℝ,
      forcingDensity ell ν A σ u=
        Far.freeRayKernel ell (-(ν:ℂ)) A σ t u*lowFrequencyAmplitudeVerticalR ell ν A σ u+
          endpointDensity ell (-(ν:ℂ)) A σ t u := by
  filter_upwards [actual_nia_free_density_dictionary ell hell hA] with ν he
  intro σ hσ t u
  have hh := he σ hσ t u
  change _=forcingDensity ell ν A σ u-endpointDensity ell (-(ν:ℂ)) A σ t u at hh
  linear_combination -hh

/-- Both physical and closed-forcing tails are ordinary L1. The density
is exactly w'(u)*s*forcing(w(u)); no undamped Frullani Bochner assertion. -/
theorem actual_forcing_tail_integrable (ell : ℕ) (hell : 2 ≤ ell)
    {A σ t : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (ht : 0 ≤ t) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ T : ℝ, t ≤ T →
      IntegrableOn (fun u : ℝ => lowFrequencyAmplitudeVerticalKernel ell ν A σ t u*
        lowFrequencyAmplitudeVerticalR ell ν A σ u*lowFrequencyAmplitudeVerticalE ell ν A σ u) (Ioi T) ∧
      IntegrableOn (forcingDensity ell ν A σ) (Ioi T) := by
  obtain ⟨C,_hC,he⟩ := actual_endpoint_tail ell hell hA hσ ht
  filter_upwards [he,Far.actual_model_tail_integrable ell hell hA hσ,
    actual_forcing_density_identity ell hell hA] with ν hend hfree hid
  intro T htT
  refine ⟨(hfree t T ht htT).1,?_⟩
  have hi := (hfree t T ht htT).2.add (hend T htT).1
  apply hi.congr
  exact Eventually.of_forall (fun u => (hid σ hσ t u).symm)

/-- Actual canonical far tail reduced to the closed meromorphic FREE
forcing on the SAME radial curve, with an o(nu) error. The finite lower
endpoint is proved o(nu) rather than silently omitted. This does not
evaluate the contour finite part or prove the physical q_N slope. -/
theorem actual_matched_forcing_model_tendsto (ell : ℕ) (hell : 2 ≤ ell)
    {A σ t : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (ht : 0 ≤ t) :
    Tendsto (fun R : ℝ => R^3*‖(∫ u : ℝ in Ioi (R^2),
      lowFrequencyAmplitudeVerticalKernel ell (1/R^3) A σ t u*lowFrequencyAmplitudeVerticalR ell (1/R^3) A σ u*
        lowFrequencyAmplitudeVerticalE ell (1/R^3) A σ u)-
      ∫ u : ℝ in Ioi (R^2),forcingDensity ell (1/R^3) A σ u‖) atTop (𝓝 0) := by
  have hf := Far.actual_matched_far_model_tendsto ell hell hA hσ ht
  have he := actual_matched_endpoint_tendsto ell hell hA hσ ht
  obtain ⟨C,_hC,hendpoint⟩ := actual_endpoint_tail ell hell hA hσ ht
  have hb : ∀ᶠ R : ℝ in atTop,
      0 ≤ R^3*‖(∫ u : ℝ in Ioi (R^2),
        lowFrequencyAmplitudeVerticalKernel ell (1/R^3) A σ t u*lowFrequencyAmplitudeVerticalR ell (1/R^3) A σ u*
          lowFrequencyAmplitudeVerticalE ell (1/R^3) A σ u)-
        ∫ u : ℝ in Ioi (R^2),forcingDensity ell (1/R^3) A σ u‖ ∧
      R^3*‖(∫ u : ℝ in Ioi (R^2),
        lowFrequencyAmplitudeVerticalKernel ell (1/R^3) A σ t u*lowFrequencyAmplitudeVerticalR ell (1/R^3) A σ u*
          lowFrequencyAmplitudeVerticalE ell (1/R^3) A σ u)-
        ∫ u : ℝ in Ioi (R^2),forcingDensity ell (1/R^3) A σ u‖ ≤
      R^3*‖(∫ u : ℝ in Ioi (R^2),
        lowFrequencyAmplitudeVerticalKernel ell (1/R^3) A σ t u*lowFrequencyAmplitudeVerticalR ell (1/R^3) A σ u*
          lowFrequencyAmplitudeVerticalE ell (1/R^3) A σ u)-
        ∫ u : ℝ in Ioi (R^2),Far.freeRayKernel ell (-(1/R^3:ℝ):ℂ) A σ t u*
          lowFrequencyAmplitudeVerticalR ell (1/R^3) A σ u‖+
      R^3*‖∫ u : ℝ in Ioi (R^2),endpointDensity ell (-(1/R^3:ℝ):ℂ) A σ t u‖ := by
    filter_upwards [eventually_ge_atTop (1:ℝ),
      Far.cubic_frequency_tendsto.eventually (actual_forcing_density_identity ell hell hA),
      Far.cubic_frequency_tendsto.eventually (Far.actual_model_tail_integrable ell hell hA hσ),
      Far.cubic_frequency_tendsto.eventually hendpoint,
      (tendsto_pow_atTop (by norm_num : 2≠0)).eventually (eventually_ge_atTop t)] with R hR hid hmodel hend htR
    constructor
    · positivity
    · have hi : (∫ u : ℝ in Ioi (R^2),forcingDensity ell (1/R^3) A σ u)=
          (∫ u : ℝ in Ioi (R^2),Far.freeRayKernel ell (-(1/R^3:ℝ):ℂ) A σ t u*
            lowFrequencyAmplitudeVerticalR ell (1/R^3) A σ u)+
          ∫ u : ℝ in Ioi (R^2),endpointDensity ell (-(1/R^3:ℝ):ℂ) A σ t u := by
        have hid0 : forcingDensity ell (1/R^3) A σ=
            fun u : ℝ => Far.freeRayKernel ell (-(1/R^3:ℝ):ℂ) A σ t u*
              lowFrequencyAmplitudeVerticalR ell (1/R^3) A σ u+
                endpointDensity ell (-(1/R^3:ℝ):ℂ) A σ t u := funext (hid σ hσ t)
        rw [hid0]
        exact MeasureTheory.integral_add (hmodel t (R^2) ht htR).2 (hend (R^2) htR).1
      rw [hi,←mul_add,sub_add_eq_sub_sub]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
  exact squeeze_zero' (hb.mono (fun _ h => h.1)) (hb.mono (fun _ h => h.2))
    (by simpa only [add_zero] using hf.add he)

end RWZ.LowFrequencyBranchFirst.FreePath
