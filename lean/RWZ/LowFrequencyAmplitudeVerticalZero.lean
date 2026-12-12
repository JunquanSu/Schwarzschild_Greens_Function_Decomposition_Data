import RWZ.LowFrequencyAmplitudeVerticalContinuity

namespace RWZ
open Set Filter ExteriorJost MeasureTheory intervalIntegral
open scoped Topology

theorem low_frequency_amplitude_vertical_zero_kernel_primitive (ell : ℕ) {A σ : ℝ}
    (hA : 0 < A) (t u : ℝ) :
    lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u = (lowFrequencyAmplitudeVerticalM ell 0 A σ u)^2*
      (lowFrequencyAmplitudeVerticalPrimitive ell 0 A σ (max t u)-
        lowFrequencyAmplitudeVerticalPrimitive ell 0 A σ t) := by
  have hc : Continuous (fun v => ((lowFrequencyAmplitudeVerticalM ell 0 A σ v)^2)⁻¹) :=
    ((low_frequency_amplitude_vertical_M_continuous ell 0 hA).pow 2).inv₀
      (fun v => pow_ne_zero 2 (low_frequency_amplitude_vertical_M_zero_nonzero ell hA v))
  unfold lowFrequencyAmplitudeVerticalPrimitive lowFrequencyAmplitudeVerticalKernel
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 (max t u)) (hc.intervalIntegrable 0 t),
    ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v hv
  dsimp only [lowFrequencyAmplitudeVerticalM]
  rw [div_pow,div_eq_mul_inv]

theorem low_frequency_amplitude_vertical_zero_primitive_continuous (ell : ℕ) {A σ : ℝ}
    (hA : 0 < A) : Continuous (lowFrequencyAmplitudeVerticalPrimitive ell 0 A σ) := by
  have hc : Continuous (fun v => ((lowFrequencyAmplitudeVerticalM ell 0 A σ v)^2)⁻¹) :=
    ((low_frequency_amplitude_vertical_M_continuous ell 0 hA).pow 2).inv₀
      (fun v => pow_ne_zero 2 (low_frequency_amplitude_vertical_M_zero_nonzero ell hA v))
  exact continuous_primitive (fun a b => hc.intervalIntegrable a b) 0

theorem low_frequency_amplitude_vertical_zero_R_continuous (ell : ℕ) {A σ : ℝ}
    (hA : 0 < A) : Continuous (lowFrequencyAmplitudeVerticalR ell 0 A σ) := by
  have hden (Z : ℂ) (_hZ : Z.re=A) : (lowFrequencyAmplitudeComplexPolynomial ell).eval (-(0:ℂ)*exteriorAnalyticRho Z) ≠ 0 := by
    simpa only [neg_zero,zero_mul,low_frequency_amplitude_complex_zero] using
      (show lowFrequencyActualUPConstant ell ≠ 0 by
        unfold lowFrequencyActualUPConstant
        exact_mod_cast (Nat.doubleFactorial_pos (2*ell-1)).ne')
  have hc := (spherical_sheet_line_continuous ell A 0 hA hden).comp
    (continuous_const.mul continuous_id : Continuous (fun t : ℝ => σ*t))
  change Continuous (fun t => (speed σ)^2*lowFrequencyAmplitudeSheetPerturbation ell (-(0:ℂ)) (exteriorRayPoint A 0 σ t))
  simpa only [low_frequency_amplitude_vertical_residual_dictionary,
    exteriorRayPoint,zero_mul,add_zero,Complex.ofReal_zero,zero_add] using
      (continuous_const.mul hc : Continuous (fun t => (speed σ)^2*
        sphericalSheetPerturbation ell 0 ((A:ℂ)+(σ*t:ℝ)*Complex.I)))

theorem low_frequency_amplitude_vertical_zero_kernel_regular (ell : ℕ) {A σ : ℝ}
    (hA : 0 < A) :
    (∀ t, Continuous (lowFrequencyAmplitudeVerticalKernel ell 0 A σ t)) ∧
      ∀ u, Continuous (fun t => lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u) := by
  have hm := low_frequency_amplitude_vertical_M_continuous ell 0 (σ:=σ) hA
  have hp := low_frequency_amplitude_vertical_zero_primitive_continuous ell (σ:=σ) hA
  constructor
  · intro t
    have hc : Continuous (fun u => (lowFrequencyAmplitudeVerticalM ell 0 A σ u)^2*
        (lowFrequencyAmplitudeVerticalPrimitive ell 0 A σ (max t u)-lowFrequencyAmplitudeVerticalPrimitive ell 0 A σ t)) :=
      (hm.pow 2).mul ((hp.comp (continuous_const.max continuous_id)).sub continuous_const)
    exact hc.congr (fun u => (low_frequency_amplitude_vertical_zero_kernel_primitive ell hA t u).symm)
  · intro u
    have hc : Continuous (fun t => (lowFrequencyAmplitudeVerticalM ell 0 A σ u)^2*
        (lowFrequencyAmplitudeVerticalPrimitive ell 0 A σ (max t u)-lowFrequencyAmplitudeVerticalPrimitive ell 0 A σ t)) :=
      continuous_const.mul ((hp.comp (continuous_id.max continuous_const)).sub hp)
    exact hc.congr (fun t => (low_frequency_amplitude_vertical_zero_kernel_primitive ell hA t u).symm)

theorem low_frequency_amplitude_vertical_zero_interaction_regular (ell : ℕ) {A σ : ℝ}
    (hA : 0 < A) :
    (∀ X, Continuous (lowFrequencyAmplitudeVerticalInteraction ell 0 A σ X)) ∧
      ∀ u, Continuous (fun X => lowFrequencyAmplitudeVerticalInteraction ell 0 A σ X u) := by
  have hr := low_frequency_amplitude_vertical_zero_R_continuous ell (σ:=σ) hA
  have hk := low_frequency_amplitude_vertical_zero_kernel_regular ell (σ:=σ) hA
  exact ⟨fun X => (((hk.1 (max (-X) 0)).comp continuous_neg).neg).mul (hr.comp continuous_neg),
    fun u => (((hk.2 (-u)).comp (continuous_neg.max continuous_const)).neg).mul continuous_const⟩

end RWZ
