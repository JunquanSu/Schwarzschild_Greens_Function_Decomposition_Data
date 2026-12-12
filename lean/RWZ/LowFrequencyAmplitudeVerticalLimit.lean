import RWZ.LowFrequencyAmplitudeVerticalZero

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

/-- Constructed zero-frequency vertical comparison profile. This defines
only a reference-operator series; it does not assign physical UP at s=0. -/
noncomputable def lowFrequencyAmplitudeVerticalZeroRatio (ell : ℕ) (A σ t : ℝ) : ℂ :=
  lowFrequencyAmplitudeOrderedEnvelope (lowFrequencyAmplitudeVerticalInteraction ell 0 A σ) (-t)

/-- Actual both-bank zero-frequency ratio limit, obtained from a common
integrable weight and ordered-series convergence. No desired limit, static
matching or common branch remainder occurs as a premise. -/
theorem low_frequency_amplitude_actual_vertical_ratio_limit (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun ν => lowFrequencyAmplitudeVerticalE ell ν A σ t) (𝓝[>] 0)
      (𝓝 (lowFrequencyAmplitudeVerticalZeroRatio ell A σ t)) := by
  classical
  obtain ⟨C,hC,he⟩ := low_frequency_amplitude_actual_vertical_ordered_identification ell hell hA hσ
  have hzero := low_frequency_amplitude_vertical_zero_interaction_regular ell (σ:=σ) hA
  have hbound (X u : ℝ) : ‖lowFrequencyAmplitudeVerticalInteraction ell 0 A σ X u‖ ≤
      ‖lowFrequencyAmplitudeVerticalWeight C u‖ := by
    apply le_of_tendsto (low_frequency_amplitude_actual_vertical_interaction_tendsto ell hell hA hσ X u).norm
    filter_upwards [he] with ν hν
    obtain ⟨K,hK,hid⟩ := hν
    rw [←hK]
    exact K.bound X u
  let K0 : LowFrequencyAmplitudeOrderedKernel (lowFrequencyAmplitudeVerticalWeight C) := {
    kernel := lowFrequencyAmplitudeVerticalInteraction ell 0 A σ
    row := hzero.1
    column := hzero.2
    support := fun X u hXu => by
      unfold lowFrequencyAmplitudeVerticalInteraction
      rw [low_frequency_amplitude_vertical_kernel_zero ell 0 A σ
        ((neg_le_neg hXu).trans (le_max_left _ _))]
      simp
    bound := hbound }
  let good : ℝ → Prop := fun ν =>
    ∃ K : LowFrequencyAmplitudeOrderedKernel (lowFrequencyAmplitudeVerticalWeight C),
      K.kernel=lowFrequencyAmplitudeVerticalInteraction ell ν A σ ∧
      ∀ t : ℝ, 0 ≤ t → lowFrequencyAmplitudeVerticalE ell ν A σ t=
        lowFrequencyAmplitudeOrderedEnvelope K.kernel (-t)
  let K : ℝ → LowFrequencyAmplitudeOrderedKernel (lowFrequencyAmplitudeVerticalWeight C) :=
    fun ν => if h : good ν then Classical.choose h else K0
  have hg : ∀ᶠ ν : ℝ in 𝓝[>] 0, good ν := he
  have hke : ∀ᶠ ν : ℝ in 𝓝[>] 0, (K ν).kernel=lowFrequencyAmplitudeVerticalInteraction ell ν A σ ∧
      ∀ t : ℝ, 0 ≤ t → lowFrequencyAmplitudeVerticalE ell ν A σ t=
        lowFrequencyAmplitudeOrderedEnvelope (K ν).kernel (-t) := by
    filter_upwards [hg] with ν hν
    simpa only [K,dif_pos hν] using Classical.choose_spec hν
  have hklim (X u : ℝ) : Tendsto (fun ν => (K ν).kernel X u) (𝓝[>] 0) (𝓝 (K0.kernel X u)) := by
    apply (low_frequency_amplitude_actual_vertical_interaction_tendsto ell hell hA hσ X u).congr'
    filter_upwards [hke] with ν hν
    exact congrFun (congrFun hν.1 X) u |>.symm
  have h := low_frequency_amplitude_ordered_envelope_tendsto K K0
    (low_frequency_amplitude_vertical_weight_integrable C)
    (low_frequency_amplitude_vertical_weight_continuous C) hklim (-t)
  apply h.congr'
  filter_upwards [hke] with ν hν
  exact (hν.2 t ht).symm

noncomputable def lowFrequencyAmplitudeVerticalZeroProfile (ell : ℕ) (A σ t : ℝ) : ℂ :=
  lowFrequencyAmplitudeVerticalM ell 0 A σ t*lowFrequencyAmplitudeVerticalZeroRatio ell A σ t

/-- Actual lateral scaled value converges to the constructed zero profile
on both genuine banks. Identification with the physical static mode is a
separate obligation, rather than an assumption hidden in this theorem. -/
theorem low_frequency_amplitude_actual_vertical_value_profile_limit (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun ν : ℝ => (-(ν:ℂ))^ell*spatialJost .axial ell σ (-(ν:ℂ))
      (exteriorRayPoint A 0 σ t)) (𝓝[>] 0) (𝓝 (lowFrequencyAmplitudeVerticalZeroProfile ell A σ t)) := by
  have hm := ((low_frequency_amplitude_vertical_M_frequency_continuous ell A σ t).tendsto 0).mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have h := hm.mul (low_frequency_amplitude_actual_vertical_ratio_limit ell hell hA hσ ht)
  apply h.congr'
  filter_upwards [low_frequency_amplitude_actual_vertical_system ell hell hA hσ] with ν hsys
  have hn := (hsys t).1
  dsimp [lowFrequencyAmplitudeVerticalE,lowFrequencyAmplitudeSheetActualRatio,lowFrequencyAmplitudeVerticalM]
  exact mul_div_cancel₀ _ hn

end RWZ
