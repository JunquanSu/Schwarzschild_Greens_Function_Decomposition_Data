import RWZ.LowFrequencyAmplitudeVerticalTail

namespace RWZ
open Set Filter ExteriorJost MeasureTheory intervalIntegral
open scoped Topology Interval

noncomputable def lowFrequencyAmplitudeVerticalPrimitive (ell : ℕ) (ν A σ t : ℝ) : ℂ :=
  ∫ u in (0:ℝ)..t, ((lowFrequencyAmplitudeVerticalM ell ν A σ u)^2)⁻¹

theorem low_frequency_amplitude_actual_vertical_primitive_derivative (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ t : ℝ,
      HasDerivAt (lowFrequencyAmplitudeVerticalPrimitive ell ν A σ)
        (((lowFrequencyAmplitudeVerticalM ell ν A σ t)^2)⁻¹) t := by
  filter_upwards [low_frequency_amplitude_actual_vertical_system ell hell hA hσ] with ν hsys t
  have hc : Continuous (fun u => ((lowFrequencyAmplitudeVerticalM ell ν A σ u)^2)⁻¹) :=
    ((low_frequency_amplitude_vertical_M_continuous ell ν (σ:=σ) hA).pow 2).inv₀
      (fun u => pow_ne_zero 2 (hsys u).1)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem low_frequency_amplitude_actual_vertical_kernel_primitive (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ t u : ℝ,
      lowFrequencyAmplitudeVerticalKernel ell ν A σ t u =
        (lowFrequencyAmplitudeVerticalM ell ν A σ u)^2*
          (lowFrequencyAmplitudeVerticalPrimitive ell ν A σ (max t u)-
            lowFrequencyAmplitudeVerticalPrimitive ell ν A σ t) := by
  filter_upwards [low_frequency_amplitude_actual_vertical_system ell hell hA hσ] with ν hsys t u
  have hc : Continuous (fun w => ((lowFrequencyAmplitudeVerticalM ell ν A σ w)^2)⁻¹) :=
    ((low_frequency_amplitude_vertical_M_continuous ell ν (σ:=σ) hA).pow 2).inv₀
      (fun w => pow_ne_zero 2 (hsys w).1)
  unfold lowFrequencyAmplitudeVerticalPrimitive lowFrequencyAmplitudeVerticalKernel
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 (max t u)) (hc.intervalIntegrable 0 t),
    ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro w hw
  dsimp only [lowFrequencyAmplitudeVerticalM]
  rw [div_pow,div_eq_mul_inv]

/-- Exact ACTUAL finite ray identity. G=vF and R_parameter=v²R_spatial
retain the path sign. The terminal term is explicitly retained here. -/
theorem low_frequency_amplitude_actual_vertical_finite_identity (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ t B : ℝ, t ≤ B →
      lowFrequencyAmplitudeVerticalE ell ν A σ B-
        lowFrequencyAmplitudeVerticalG ell ν A σ B*
          (lowFrequencyAmplitudeVerticalPrimitive ell ν A σ B-lowFrequencyAmplitudeVerticalPrimitive ell ν A σ t)-
        lowFrequencyAmplitudeVerticalE ell ν A σ t =
      ∫ u in t..B, lowFrequencyAmplitudeVerticalKernel ell ν A σ t u*
        lowFrequencyAmplitudeVerticalR ell ν A σ u*lowFrequencyAmplitudeVerticalE ell ν A σ u := by
  filter_upwards [low_frequency_amplitude_actual_vertical_system ell hell hA hσ,
    low_frequency_amplitude_actual_vertical_regular ell hell hA hσ,
    low_frequency_amplitude_actual_vertical_primitive_derivative ell hell hA hσ,
    low_frequency_amplitude_actual_vertical_kernel_primitive ell hell hA hσ]
    with ν hsys hreg hP hK t B htB
  let E := lowFrequencyAmplitudeVerticalE ell ν A σ
  let G := lowFrequencyAmplitudeVerticalG ell ν A σ
  let M := lowFrequencyAmplitudeVerticalM ell ν A σ
  let P := lowFrequencyAmplitudeVerticalPrimitive ell ν A σ
  let R := lowFrequencyAmplitudeVerticalR ell ν A σ
  have hg (u : ℝ) : HasDerivAt (fun w => E w-G w*(P w-P t))
      (R u*M u^2*E u*(P u-P t)) u := by
    apply ((hsys u).2.1.sub ((hsys u).2.2.mul ((hP u).sub_const (P t)))).congr_deriv
    have hn := (hsys u).1
    change M u ≠ 0 at hn
    dsimp [E,G,M,P,R]
    field_simp [hn]
  have hcP : Continuous P := continuous_iff_continuousAt.mpr (fun u => (hP u).continuousAt)
  have hcM : Continuous M := low_frequency_amplitude_vertical_M_continuous ell ν hA
  have hi : IntervalIntegrable (fun u => R u*M u^2*E u*(P u-P t)) volume t B :=
    (((hreg.2.2.1.mul (hcM.pow 2)).mul hreg.1).mul (hcP.sub continuous_const)).intervalIntegrable t B
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hg u) hi
  have he : (∫ u in t..B, R u*M u^2*E u*(P u-P t)) =
      ∫ u in t..B, lowFrequencyAmplitudeVerticalKernel ell ν A σ t u*R u*E u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le htB] at hu
    dsimp only
    rw [hK t u,max_eq_right hu.1]
    change R u*M u^2*E u*(P u-P t)=M u^2*(P u-P t)*R u*E u
    ring
  rw [he] at h
  simpa only [sub_self,mul_zero,sub_zero] using h.symm

end RWZ
