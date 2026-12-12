import RWZ.LowFrequencyAmplitudeVerticalStateTail

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

theorem low_frequency_amplitude_sheet_first_frequency_continuous (ell : ℕ) (Z : ℂ) :
    Continuous (fun s => lowFrequencyAmplitudeSheetFirst ell s Z) := by
  let r := exteriorAnalyticRho Z
  have harg : Continuous (fun s : ℂ => s*r) := continuous_id.mul continuous_const
  have hP := (lowFrequencyAmplitudeComplexPolynomial ell).continuous.comp harg
  have hP' := (lowFrequencyAmplitudeComplexPolynomial ell).derivative.continuous.comp harg
  have hY : Continuous (fun s => lowFrequencyAmplitudeEnvelope ell s r) := hP.div_const _
  have hY' : Continuous (fun s => lowFrequencyAmplitudeEnvelopeFirst ell s r) :=
    ((harg.mul hP').sub (continuous_const.mul hP)).div_const _
  exact ((continuous_neg.mul continuous_const).cexp).mul
    ((continuous_const.mul hY').sub (continuous_id.mul hY))

noncomputable def lowFrequencyAmplitudeVerticalZeroFirst (ell : ℕ) (A σ t : ℝ) : ℂ :=
  (lowFrequencyAmplitudeVerticalZeroG ell A σ t/speed σ+
    lowFrequencyAmplitudeVerticalZeroProfile ell A σ t*
      lowFrequencyAmplitudeSheetFirst ell 0 (exteriorRayPoint A 0 σ t))/
        lowFrequencyAmplitudeVerticalM ell 0 A σ t

/-- ACTUAL ordinary spatial derivative profile on both NIA banks. This is
not the ray derivative: dividing the path flux by speed retains its factor. -/
theorem low_frequency_amplitude_actual_vertical_first_profile_limit (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun ν : ℝ => (-(ν:ℂ))^ell*deriv (spatialJost .axial ell σ (-(ν:ℂ)))
      (exteriorRayPoint A 0 σ t)) (𝓝[>] 0) (𝓝 (lowFrequencyAmplitudeVerticalZeroFirst ell A σ t)) := by
  have hm := ((low_frequency_amplitude_vertical_M_frequency_continuous ell A σ t).tendsto 0).mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hj : Tendsto (fun ν : ℝ => lowFrequencyAmplitudeSheetFirst ell (-(ν:ℂ)) (exteriorRayPoint A 0 σ t))
      (𝓝[>] 0) (𝓝 (lowFrequencyAmplitudeSheetFirst ell 0 (exteriorRayPoint A 0 σ t))) := by
    have h := ((low_frequency_amplitude_sheet_first_frequency_continuous ell (exteriorRayPoint A 0 σ t)).comp
      Complex.continuous_ofReal.neg).tendsto 0
    simpa only [Function.comp_apply,Complex.ofReal_zero,neg_zero] using h.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have h := (((low_frequency_amplitude_actual_vertical_G_profile_limit ell hell hA hσ ht).div_const (speed σ)).add
    ((low_frequency_amplitude_actual_vertical_value_profile_limit ell hell hA hσ ht).mul hj)).div hm
      (low_frequency_amplitude_vertical_M_zero_nonzero ell hA t)
  have hv : speed σ ≠ 0 := by rcases hσ with rfl|rfl <;> simp [speed]
  apply h.congr'
  filter_upwards [low_frequency_amplitude_actual_vertical_system ell hell hA hσ] with ν hsys
  have hn := (hsys t).1
  dsimp [lowFrequencyAmplitudeVerticalG,lowFrequencyAmplitudeSheetActualFlux,lowFrequencyAmplitudeVerticalM] at hn ⊢
  field_simp [hn,hv]

theorem low_frequency_amplitude_actual_vertical_rows_profile_limit (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun ν : ℝ => ((-(ν:ℂ))^ell*spatialJost .axial ell σ (-(ν:ℂ)) (exteriorRayPoint A 0 σ t),
      (-(ν:ℂ))^ell*deriv (spatialJost .axial ell σ (-(ν:ℂ))) (exteriorRayPoint A 0 σ t))) (𝓝[>] 0)
      (𝓝 (lowFrequencyAmplitudeVerticalZeroProfile ell A σ t,lowFrequencyAmplitudeVerticalZeroFirst ell A σ t)) :=
  (low_frequency_amplitude_actual_vertical_value_profile_limit ell hell hA hσ ht).prodMk_nhds
    (low_frequency_amplitude_actual_vertical_first_profile_limit ell hell hA hσ ht)

end RWZ
