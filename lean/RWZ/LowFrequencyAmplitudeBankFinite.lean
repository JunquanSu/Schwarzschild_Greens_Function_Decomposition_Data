import RWZ.LowFrequencyAmplitudeBankTail

namespace RWZ
open Set Filter ExteriorJost MeasureTheory intervalIntegral
open scoped Topology

/-- True actual finite comparison identity over every small angular
direction in the compatible bank. Only t>=0 is used. The terminal term is
retained and the clamped primitive agrees with the TRUE reference there. -/
theorem low_frequency_amplitude_bank_actual_finite_identity (ell : ℕ) (hell : 2≤ell) (A : ℝ) (hA : 0<A) :
    LowFrequencyAmplitudeBankEventually (fun s => ∀ σ : ℝ, (σ=1 ∨ σ= -1) → 0≤(damping s σ).re →
      ∀ t B : ℝ, 0≤t → t≤B →
        lowFrequencyAmplitudeAngularE ell s A σ B-
          lowFrequencyAmplitudeAngularG ell s A σ B*
            (lowFrequencyAmplitudeBankPrimitive ell s A σ B-lowFrequencyAmplitudeBankPrimitive ell s A σ t)-
          lowFrequencyAmplitudeAngularE ell s A σ t=
            ∫ u in t..B, lowFrequencyAmplitudeAngularKernel ell s A σ t u*
              lowFrequencyAmplitudeAngularR ell s A σ u*lowFrequencyAmplitudeAngularE ell s A σ u) := by
  apply (low_frequency_amplitude_bank_window_and (low_frequency_amplitude_bank_actual_system ell hell A hA)
    (low_frequency_amplitude_bank_window_and (low_frequency_amplitude_bank_actual_state_regular ell hell A hA)
      (low_frequency_amplitude_bank_window_and (low_frequency_amplitude_bank_actual_primitive_derivative ell A hA)
        (low_frequency_amplitude_bank_actual_kernel_primitive ell A hA)))).mono
  intro ν hν s hsn σ hσ hd t B ht htB
  have hp := hν s hsn
  have hsys := hp.1 σ hσ hd
  have hreg := hp.2.1 σ hσ hd
  have hP := hp.2.2.1 σ hσ hd
  have hK := hp.2.2.2 σ hσ hd
  let E := lowFrequencyAmplitudeAngularE ell s A σ
  let G := lowFrequencyAmplitudeAngularG ell s A σ
  let M := lowFrequencyAmplitudeAngularM ell s A σ
  let P := lowFrequencyAmplitudeBankPrimitive ell s A σ
  let R := lowFrequencyAmplitudeAngularR ell s A σ
  have hPd (u : ℝ) (hu : 0≤u) : HasDerivAt P ((M u^2)⁻¹) u := by
    simpa only [max_eq_left hu] using hP u
  have hg (u : ℝ) (hu : u ∈ Icc t B) : HasDerivAt (fun w => E w-G w*(P w-P t))
      (R u*M u^2*E u*(P u-P t)) u := by
    have hu0 := ht.trans hu.1
    apply ((hsys u hu0).2.1.sub ((hsys u hu0).2.2.mul ((hPd u hu0).sub_const (P t)))).congr_deriv
    have hn := (hsys u hu0).1
    change M u ≠ 0 at hn
    dsimp [E,G,M,P,R]
    field_simp [hn]
  have hcP : Continuous P := continuous_iff_continuousAt.mpr (fun u => (hP u).continuousAt)
  have hcM : Continuous (fun u : ℝ => M (max u 0)) :=
    (low_frequency_amplitude_angular_reference_vertical_continuous ell s A σ hA).comp
      (continuous_id.max continuous_const)
  have hgcont : Continuous (fun u : ℝ => R (max u 0)*M (max u 0)^2*E (max u 0)*(P u-P t)) :=
    ((hreg.2.2.mul (hcM.pow 2)).mul hreg.1).mul (hcP.sub continuous_const)
  have hi : IntervalIntegrable (fun u => R u*M u^2*E u*(P u-P t)) volume t B := by
    apply (hgcont.intervalIntegrable t B).congr
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [uIoc_of_le htB] at hu
    simp only [max_eq_left (ht.trans hu.1.le)]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => hg u (by
    simpa only [uIcc_of_le htB] using hu)) hi
  have heq : (∫ u in t..B, R u*M u^2*E u*(P u-P t))=
      ∫ u in t..B, lowFrequencyAmplitudeAngularKernel ell s A σ t u*R u*E u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le htB] at hu
    dsimp only
    rw [hK t ht u,max_eq_right hu.1]
    change R u*M u^2*E u*(P u-P t)=M u^2*(P u-P t)*R u*E u
    ring
  rw [heq] at h
  simpa only [sub_self,mul_zero,sub_zero] using h.symm

end RWZ
