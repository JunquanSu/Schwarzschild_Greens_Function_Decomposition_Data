import RWZ.LowFrequencyAmplitudeActualUnit
import RWZ.LowFrequencyAmplitudeFiniteIdentity

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

/-- Derived boundedness of the ACTUAL ratio on a right half-line. The
bound may depend on s; no uniform low-frequency amplitude is assumed. -/
theorem low_frequency_amplitude_actual_ratio_bounded (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {s : ℂ} (hs : lowFrequencyAmplitudeSector ell s)
    (hs0 : s ≠ 0) (hd : 0 ≤ (ExteriorJost.damping s σ).re) :
    ∃ A : ℝ, 0 < A ∧ ∀ X, 0 ≤ X → ‖lowFrequencyAmplitudeActualRatio ell σ s X‖ ≤ A := by
  have hu := low_frequency_amplitude_actual_ratio_unit ell hell hσ hs hs0 hd
  have he : ∀ᶠ X : ℝ in atTop, ‖lowFrequencyAmplitudeActualRatio ell σ s X‖ < 2 :=
    hu.norm.eventually (eventually_lt_nhds (by norm_num : ‖(1:ℂ)‖ < (2:ℝ)))
  obtain ⟨B,hB⟩ := eventually_atTop.mp he
  let T := max B 0
  have hc : Continuous (lowFrequencyAmplitudeActualRatio ell σ s) :=
    continuous_iff_continuousAt.mpr (fun X => (low_frequency_amplitude_actual_ratio_derivative ell hell σ hs X).continuousAt)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=T)).bddAbove_image hc.norm.continuousOn
  refine ⟨max C 2+1, by linarith [le_max_right C 2],?_⟩
  intro X hX
  by_cases hXT : X ≤ T
  · have h := hC ⟨X,⟨hX,hXT⟩,rfl⟩
    linarith [le_max_left C 2]
  · have h := hB X (le_trans (le_max_left B 0) (le_of_not_ge hXT))
    linarith [le_max_right C 2]

theorem low_frequency_amplitude_reference_right_bound (ell : ℕ) {s : ℂ}
    (hs : lowFrequencyAmplitudeSector ell s) {X : ℝ} (hX : 0 ≤ X) :
    ‖lowFrequencyAmplitudeReference ell s X‖ ≤
      lowFrequencyAmplitudeMajorant ell s (exteriorRho 0) := by
  have hr := lt_trans zero_lt_one (exterior_rho_gt_one X)
  have hr0 := lt_trans zero_lt_one (exterior_rho_gt_one 0)
  have he : ‖Complex.exp (-s*(X:ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    nlinarith [hs.1]
  unfold lowFrequencyAmplitudeReference
  rw [norm_mul]
  calc
    _ ≤ 1*lowFrequencyAmplitudeMajorant ell s (exteriorRho X) :=
      mul_le_mul he (low_frequency_amplitude_envelope_norm ell s hr) (norm_nonneg _) (by norm_num)
    _ ≤ _ := by
      rw [one_mul]
      exact low_frequency_amplitude_majorant_antitone ell s hr0 (static_infinity_rho_monotone hX)

theorem low_frequency_amplitude_perturbation_integrable (ell : ℕ) {s : ℂ}
    (hs : lowFrequencyAmplitudeSector ell s) (a : ℝ) :
    IntegrableOn (lowFrequencyAmplitudePerturbation ell s) (Ioi a) := by
  have hB : 0 ≤ 2*lowFrequencyAmplitudeResidualConstant ell := by
    dsimp [lowFrequencyAmplitudeResidualConstant]; positivity
  apply ((low_frequency_amplitude_tail_integrable a).const_mul
    (2*lowFrequencyAmplitudeResidualConstant ell)).mono'
      (low_frequency_amplitude_perturbation_continuous ell hs).aestronglyMeasurable.restrict
  filter_upwards [] with X
  have hr := exterior_rho_gt_one X
  have hrp : 0 < exteriorRho X := by linarith
  have hrm : 0 ≤ exteriorRho X-1 := by linarith
  apply (low_frequency_amplitude_perturbation_bound ell hs X).trans
  rw [mul_div_assoc]
  simpa only [mul_div_assoc] using div_le_div_of_nonneg_left (mul_nonneg hB hrm) (pow_pos hrp 3)
    (pow_le_pow_right₀ hr.le (by decide : (3:ℕ)≤4))

end RWZ
