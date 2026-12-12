import RWZ.LowFrequencyAmplitudeNormalizationWronskian
import RWZ.LowFrequencyAmplitudeNormalizationModel
import RWZ.StaticHorizonComplex

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

noncomputable def lowFrequencyAmplitudeNormalizationW (ell : ℕ) (A σ t : ℝ) : ℂ :=
  StaticHorizonComplex.value ell (exteriorRayPoint A 0 σ t)*lowFrequencyAmplitudeNormalizationJ ell A σ t-
    lowFrequencyAmplitudeNormalizationY ell A σ t*deriv (StaticHorizonComplex.value ell) (exteriorRayPoint A 0 σ t)

theorem low_frequency_amplitude_normalization_actual_W_constant (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) {t : ℝ} (ht : 0 ≤ t) :
    lowFrequencyAmplitudeNormalizationW ell A σ t=lowFrequencyAmplitudeNormalizationW ell A σ 0 := by
  apply low_frequency_amplitude_normalization_wronskian_constant ell hell hA hσ _ _ ht
  · intro u hu
    have hZ := StaticHorizonComplex.ray_domain hA σ u
    have hh := (StaticHorizonComplex.ordinary_rows ell hell hZ).1
    have h := low_frequency_amplitude_vertical_comp_derivative A σ u hh
    simpa only [hh.deriv] using h
  · intro u hu
    have hZ := StaticHorizonComplex.ray_domain hA σ u
    have hh := (StaticHorizonComplex.ordinary_rows ell hell hZ).2
    simpa only [mul_assoc] using low_frequency_amplitude_vertical_comp_derivative A σ u hh

/-- The second ACTUAL Wronskian normalization. It uses the finite physical
H0 polynomial, the actual zero-profile unit and proved sharp flux tail.
Neither the desired UP leading coefficient nor an endpoint W is assumed. -/
theorem low_frequency_amplitude_normalization_actual_W_limit (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    Tendsto (lowFrequencyAmplitudeNormalizationW ell A σ) atTop
      (𝓝 (-(staticInfinityNormalization ell:ℂ)*lowFrequencyActualUPConstant ell)) := by
  have hB : Tendsto (fun t : ℝ => StaticHorizonComplex.value ell (exteriorRayPoint A 0 σ t)*
      lowFrequencyAmplitudeSheetFirst ell 0 (exteriorRayPoint A 0 σ t)-
        lowFrequencyAmplitudeVerticalM ell 0 A σ t*deriv (StaticHorizonComplex.value ell) (exteriorRayPoint A 0 σ t))
      atTop (𝓝 (-(staticInfinityNormalization ell:ℂ)*lowFrequencyActualUPConstant ell)) := by
    apply (StaticHorizonComplex.actual_ray_bracket_limit ell hell hA hσ).congr'
    exact Eventually.of_forall (fun t => by
      have hd : deriv (StaticHorizonComplex.model ell (lowFrequencyActualUPConstant ell))
          (exteriorRayPoint A 0 σ t)=lowFrequencyAmplitudeSheetFirst ell 0 (exteriorRayPoint A 0 σ t) := by
        change deriv (fun W : ℂ => lowFrequencyActualUPConstant ell/(exteriorAnalyticRho W)^ell) _ = _
        exact low_frequency_amplitude_normalization_model_ordinary ell _ (StaticHorizonComplex.ray_domain hA σ t)
      dsimp only
      rw [hd]
      dsimp only [StaticHorizonComplex.model]
      rw [←low_frequency_amplitude_normalization_zero_reference ell A σ t])
  have hF := low_frequency_amplitude_normalization_horizon_flux_zero ell hell hA hσ
    (StaticHorizonComplex.ray_value_leading ell hell hA hσ)
  have h := ((low_frequency_amplitude_zero_ratio_unit ell hell hA hσ).mul hB).add hF
  simp only [one_mul,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  dsimp only [lowFrequencyAmplitudeNormalizationW,lowFrequencyAmplitudeNormalizationY,lowFrequencyAmplitudeNormalizationJ]
  rw [low_frequency_amplitude_zero_extension_eq ell hell hA hσ ht]
  ring

theorem low_frequency_amplitude_normalization_actual_anchor_W (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    wronskian (staticInfinityHorizon .axial ell 1:ℂ) (((deriv (staticInfinityHorizon .axial ell) 1:ℝ):ℂ))
      (lowFrequencyAmplitudeOriginAnchor ell σ).1 (lowFrequencyAmplitudeOriginAnchor ell σ).2 =
        -(staticInfinityNormalization ell:ℂ)*lowFrequencyActualUPConstant ell := by
  have hlim := low_frequency_amplitude_normalization_actual_W_limit ell hell (A:=1) (by norm_num) hσ
  have he : lowFrequencyAmplitudeNormalizationW ell 1 σ =ᶠ[atTop]
      (fun _ : ℝ => lowFrequencyAmplitudeNormalizationW ell 1 σ 0) := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact low_frequency_amplitude_normalization_actual_W_constant ell hell (by norm_num) hσ ht
  have hw := tendsto_nhds_unique (hlim.congr' he) tendsto_const_nhds
  have hp := low_frequency_amplitude_normalization_profile_rows ell hell (A:=1) (by norm_num) hσ (t:=0) le_rfl
  have hZ1 : (1:ℂ) ∈ exteriorAnalyticDomain := Or.inl (by change 0<(1:ℂ).re; norm_num)
  have hval : StaticHorizonComplex.value ell (1:ℂ)=(staticInfinityHorizon .axial ell 1:ℂ) := by
    simpa only [Complex.ofReal_one] using StaticHorizonComplex.real_value ell (x:=1) (by norm_num)
  have hreal : deriv (StaticHorizonComplex.value ell) (1:ℂ)=((deriv (staticInfinityHorizon .axial ell) 1:ℝ):ℂ) := by
    rw [(StaticHorizonComplex.value_hasDeriv ell hZ1).deriv]
    simpa only [Complex.ofReal_one] using StaticHorizonComplex.real_first ell (x:=1) (by norm_num)
  dsimp only [lowFrequencyAmplitudeNormalizationW] at hw
  simp only [exteriorRayPoint,zero_mul,mul_zero,Complex.ofReal_zero,Complex.ofReal_one,add_zero] at hw
  rw [hp.1,hp.2,hval,hreal] at hw
  exact hw.symm

end RWZ
