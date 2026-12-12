import RWZ.LowFrequencyAmplitudeBankRegular
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace RWZ
open Set Filter ExteriorJost MeasureTheory intervalIntegral
open scoped Topology

noncomputable def lowFrequencyAmplitudeBankPrimitive (ell : ℕ) (s : ℂ) (A σ t : ℝ) : ℂ :=
  ∫ u in (0:ℝ)..t,
    ((lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ (max u 0)))^2)⁻¹

theorem low_frequency_amplitude_bank_actual_primitive_derivative (ell : ℕ) (A : ℝ) (hA : 0<A) :
    LowFrequencyAmplitudeBankEventually (fun s => ∀ σ : ℝ, (σ=1 ∨ σ= -1) → 0≤(damping s σ).re →
      ∀ t : ℝ, HasDerivAt (lowFrequencyAmplitudeBankPrimitive ell s A σ)
        (((lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ (max t 0)))^2)⁻¹) t) := by
  apply (low_frequency_amplitude_bank_actual_regular ell A hA).mono
  intro ν hν s hsn σ hσ hd t
  have hc := (hν s hsn σ hσ hd).2.1
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- True reference kernel on the physical half-ray, without asserting
reference nonvanishing at negative ray parameters. -/
theorem low_frequency_amplitude_bank_actual_kernel_primitive (ell : ℕ) (A : ℝ) (hA : 0<A) :
    LowFrequencyAmplitudeBankEventually (fun s => ∀ σ : ℝ, (σ=1 ∨ σ= -1) → 0≤(damping s σ).re →
      ∀ t : ℝ, 0≤t → ∀ u : ℝ,
        lowFrequencyAmplitudeAngularKernel ell s A σ t u=
          (lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ u))^2*
            (lowFrequencyAmplitudeBankPrimitive ell s A σ (max t u)-lowFrequencyAmplitudeBankPrimitive ell s A σ t)) := by
  apply (low_frequency_amplitude_bank_actual_regular ell A hA).mono
  intro ν hν s hsn σ hσ hd t ht u
  have hc := (hν s hsn σ hσ hd).2.1
  rw [low_frequency_amplitude_angular_kernel_primitive]
  unfold lowFrequencyAmplitudeBankPrimitive
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 (max t u)) (hc.intervalIntegrable 0 t)]
  congr 1
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le (le_max_left t u)] at hv
  simp only [max_eq_left (ht.trans hv.1),inv_pow]

theorem low_frequency_amplitude_bank_actual_kernel_integrable (ell : ℕ) (A : ℝ) (hA : 0<A) :
    LowFrequencyAmplitudeBankEventually (fun s => ∀ σ : ℝ, (σ=1 ∨ σ= -1) → 0≤(damping s σ).re →
      ∀ t : ℝ, 0≤t → ∀ u : ℝ,
        IntervalIntegrable (fun v => (lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ u)/
          lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ v))^2) volume t (max t u)) := by
  apply (low_frequency_amplitude_bank_actual_reference_nonzero ell A hA).mono
  intro ν hν s hsn σ hσ hd t ht u
  have hM := low_frequency_amplitude_angular_reference_vertical_continuous ell s A σ hA
  have hc : ContinuousOn (fun v => (lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ u)/
      lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ v))^2) (Icc t (max t u)) :=
    (continuous_const.continuousOn.div hM.continuousOn (fun v hv => hν s hsn σ hσ hd v (ht.trans hv.1))).pow 2
  exact hc.intervalIntegrable_of_Icc (le_max_left t u)

theorem low_frequency_amplitude_bank_actual_kernel_bound (ell : ℕ) (A : ℝ) (hA : 0<A) :
    ∃ B : ℝ, 0<B ∧ LowFrequencyAmplitudeBankEventually (fun s =>
      ∀ σ : ℝ, (σ=1 ∨ σ= -1) → 0≤(damping s σ).re → ∀ t u : ℝ, 0≤t →
        ‖lowFrequencyAmplitudeAngularKernel ell s A σ t u‖ ≤ B*max (u-t) 0 ∧
        ‖lowFrequencyAmplitudeAngularPathKernel ell s A σ t u‖ ≤ B*max (u-t) 0) := by
  obtain ⟨B,hB,he⟩ := low_frequency_amplitude_bank_actual_reference_ratio ell A hA
  refine ⟨B^2,pow_pos hB _,he.mono ?_⟩
  intro ν hν s hsn σ hσ hd t u ht
  have hb : ‖lowFrequencyAmplitudeAngularKernel ell s A σ t u‖ ≤ B^2*max (u-t) 0 := by
    by_cases htu : t≤u
    · rw [lowFrequencyAmplitudeAngularKernel,max_eq_right htu,max_eq_left (sub_nonneg.mpr htu)]
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a:=t) (b:=u) (C:=B^2)
        (f:=fun v => (lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ u)/
          lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ v))^2) (by
          intro v hv
          rw [uIoc_of_le htu] at hv
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hν s hsn σ hσ hd v u (ht.trans hv.1.le) hv.2) 2)
      simpa only [abs_of_nonneg (sub_nonneg.mpr htu)] using hn
    · rw [lowFrequencyAmplitudeAngularKernel,max_eq_left (le_of_not_ge htu),integral_same]
      simp only [norm_zero]
      positivity
  refine ⟨hb,?_⟩
  rw [low_frequency_amplitude_angular_path_kernel ell s A t u hσ,norm_neg]
  exact hb

theorem low_frequency_amplitude_bank_actual_kernel_regular (ell : ℕ) (A : ℝ) (hA : 0<A) :
    LowFrequencyAmplitudeBankEventually (fun s => ∀ σ : ℝ, (σ=1 ∨ σ= -1) → 0≤(damping s σ).re →
      (∀ t : ℝ, 0≤t → Continuous (lowFrequencyAmplitudeAngularKernel ell s A σ t)) ∧
      (∀ u : ℝ, Continuous (fun t : ℝ => lowFrequencyAmplitudeAngularKernel ell s A σ (max t 0) u))) := by
  apply (low_frequency_amplitude_bank_window_and (low_frequency_amplitude_bank_actual_primitive_derivative ell A hA)
    (low_frequency_amplitude_bank_actual_kernel_primitive ell A hA)).mono
  intro ν hν s hsn σ hσ hd
  have hp := hν s hsn
  have hP := hp.1 σ hσ hd
  have hK := hp.2 σ hσ hd
  have hcP : Continuous (lowFrequencyAmplitudeBankPrimitive ell s A σ) :=
    continuous_iff_continuousAt.mpr (fun t => (hP t).continuousAt)
  have hM := low_frequency_amplitude_angular_reference_vertical_continuous ell s A σ hA
  constructor
  · intro t ht
    have hc : Continuous (fun u : ℝ =>
        (lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ u))^2*
          (lowFrequencyAmplitudeBankPrimitive ell s A σ (max t u)-lowFrequencyAmplitudeBankPrimitive ell s A σ t)) :=
      (hM.pow 2).mul ((hcP.comp (continuous_const.max continuous_id)).sub continuous_const)
    exact hc.congr (fun u => (hK t ht u).symm)
  · intro u
    have hmax : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
    have hc : Continuous (fun t : ℝ =>
        (lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ u))^2*
          (lowFrequencyAmplitudeBankPrimitive ell s A σ (max (max t 0) u)-
            lowFrequencyAmplitudeBankPrimitive ell s A σ (max t 0))) :=
      continuous_const.mul ((hcP.comp (hmax.max continuous_const)).sub (hcP.comp hmax))
    exact hc.congr (fun t => (hK (max t 0) (le_max_right _ _) u).symm)

end RWZ
