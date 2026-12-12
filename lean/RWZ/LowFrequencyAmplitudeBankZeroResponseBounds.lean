import RWZ.LowFrequencyAmplitudeBankZeroResponseResolvent

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

noncomputable def lowFrequencyAmplitudeZeroResponseRho (A σ t : ℝ) : ℂ :=
  exteriorAnalyticRho (exteriorRayPoint A 0 σ t)

theorem low_frequency_amplitude_zero_response_reference_formula (ell : ℕ) (Z : ℂ) :
    lowFrequencyAmplitudeZeroResponseM ell Z=lowFrequencyActualUPConstant ell/(exteriorAnalyticRho Z)^ell := by
  simp only [lowFrequencyAmplitudeZeroResponseM,lowFrequencyAmplitudeSheetReference,
    lowFrequencyAmplitudeEnvelope,neg_zero,zero_mul,Complex.exp_zero,one_mul,
    low_frequency_amplitude_complex_zero]

theorem low_frequency_amplitude_zero_response_radial_bounds {A σ : ℝ}
    (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ t : ℝ, 0≤t →
      c*(1+t)≤‖lowFrequencyAmplitudeZeroResponseRho A σ t‖ ∧
        ‖lowFrequencyAmplitudeZeroResponseRho A σ t‖≤C*(1+t) := by
  obtain ⟨c,C,hc,hC,he⟩ := spherical_sheet_actual_radial_comparable A hA
  refine ⟨c,C,hc,hC,?_⟩
  intro t ht
  have h := he (exteriorRayPoint A 0 σ t) (by simp [exterior_ray_re])
  rcases hσ with rfl|rfl <;> simpa [lowFrequencyAmplitudeZeroResponseRho,exteriorRayPoint,abs_of_nonneg ht] using h

/-- The actual unit static field on a ray is the SAME constructed zero
ratio, with the already proved absolute normalization cancelled exactly. -/
theorem low_frequency_amplitude_zero_response_static_ratio (ell : ℕ) (hell : 2≤ell)
    {A σ t : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) (ht : 0≤t) :
    (lowFrequencyAmplitudeZeroResponseRho A σ t)^ell*
      StaticInfinityComplex.value ell (exteriorRayPoint A 0 σ t)=
        lowFrequencyAmplitudeVerticalZeroRatio ell A σ t := by
  let r := lowFrequencyAmplitudeZeroResponseRho A σ t
  have hr : r≠0 := StaticHorizonComplex.rho_nonzero (StaticHorizonComplex.ray_domain hA σ t)
  have hc : lowFrequencyActualUPConstant ell≠0 := by
    simpa only [zero_mul,low_frequency_amplitude_complex_zero] using
      low_frequency_amplitude_zero_response_polynomial_guard ell (exteriorRayPoint A 0 σ t)
  have he := low_frequency_amplitude_actual_zero_ratio_complex_field ell hell hA hσ ht
  rw [←low_frequency_amplitude_zero_response_M_dictionary ell A σ t,
    low_frequency_amplitude_zero_response_reference_formula] at he
  change (lowFrequencyActualUPConstant ell/r^ell)*lowFrequencyAmplitudeVerticalZeroRatio ell A σ t=
    lowFrequencyActualUPConstant ell*StaticInfinityComplex.value ell (exteriorRayPoint A 0 σ t) at he
  have hh : lowFrequencyActualUPConstant ell*lowFrequencyAmplitudeVerticalZeroRatio ell A σ t=
      lowFrequencyActualUPConstant ell*(r^ell*StaticInfinityComplex.value ell (exteriorRayPoint A 0 σ t)) := by
    calc
      _ = r^ell*((lowFrequencyActualUPConstant ell/r^ell)*lowFrequencyAmplitudeVerticalZeroRatio ell A σ t) := by
        field_simp [hr]
      _ = r^ell*(lowFrequencyActualUPConstant ell*StaticInfinityComplex.value ell (exteriorRayPoint A 0 σ t)) := by rw [he]
      _ = _ := by ring
  exact (mul_left_cancel₀ hc hh).symm

/-- Actual static fundamental fields have their natural radial weights
bounded on the ENTIRE physical ray. Constants are derived from actual
H0 leading and actual zero-series bounds, not supplied as assumptions. -/
theorem low_frequency_amplitude_zero_response_static_field_bounds (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∃ B : ℝ, 0<B ∧ ∀ t : ℝ, 0≤t →
      ‖StaticHorizonComplex.value ell (exteriorRayPoint A 0 σ t)/
        (lowFrequencyAmplitudeZeroResponseRho A σ t)^(ell+1)‖≤B ∧
      ‖(lowFrequencyAmplitudeZeroResponseRho A σ t)^ell*
        StaticInfinityComplex.value ell (exteriorRayPoint A 0 σ t)‖≤B := by
  have hHc : Continuous (fun t : ℝ => StaticHorizonComplex.value ell (exteriorRayPoint A 0 σ t)) :=
    continuous_iff_continuousAt.mpr (fun t => (low_frequency_amplitude_vertical_comp_derivative A σ t
      (StaticHorizonComplex.value_hasDeriv ell (StaticHorizonComplex.ray_domain hA σ t))).continuousAt)
  have hrc : Continuous (lowFrequencyAmplitudeZeroResponseRho A σ) :=
    continuous_iff_continuousAt.mpr (fun t => (low_frequency_amplitude_vertical_comp_derivative A σ t
      (low_frequency_amplitude_sheet_rho_derivative _ (StaticHorizonComplex.ray_domain hA σ t))).continuousAt)
  have hrn (t : ℝ) : lowFrequencyAmplitudeZeroResponseRho A σ t≠0 :=
    StaticHorizonComplex.rho_nonzero (StaticHorizonComplex.ray_domain hA σ t)
  have hscaled := hHc.div (hrc.pow (ell+1)) (fun t => pow_ne_zero _ (hrn t))
  obtain ⟨BH,hBH,hHb⟩ := low_frequency_amplitude_continuous_right_bound hscaled
    (StaticHorizonComplex.ray_value_leading ell hell hA hσ).norm
  obtain ⟨C,hC,K,hK⟩ := low_frequency_amplitude_zero_ordered_kernel ell hell hA hσ
  let E := Real.exp (ExteriorJost.mass (lowFrequencyAmplitudeVerticalWeight C))
  have hE : 0<E := Real.exp_pos _
  refine ⟨BH+E,add_pos hBH hE,?_⟩
  intro t ht
  refine ⟨(hHb t ht).trans (le_add_of_nonneg_right hE.le),?_⟩
  rw [low_frequency_amplitude_zero_response_static_ratio ell hell hA hσ ht]
  have he : ‖lowFrequencyAmplitudeVerticalZeroRatio ell A σ t‖≤E := by
    simpa only [hK,lowFrequencyAmplitudeVerticalZeroRatio] using low_frequency_amplitude_ordered_envelope_bound K
      (low_frequency_amplitude_vertical_weight_integrable C) (low_frequency_amplitude_vertical_weight_continuous C) (-t)
  exact he.trans (le_add_of_nonneg_left hBH.le)

end RWZ
