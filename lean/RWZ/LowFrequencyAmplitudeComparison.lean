import RWZ.LowFrequencyAmplitudeKernel
import RWZ.LowFrequencyAmplitudePerturbation

namespace RWZ
open Set Filter MeasureTheory Finset
open scoped Topology

/-- The corrected reference equation with the actual RW potential and
the explicitly constructed perturbation, not an assumed error term. -/
theorem low_frequency_amplitude_reference_corrected_ode (ell : ℕ) {s : ℂ}
    (hs : lowFrequencyAmplitudeSector ell s) (X : ℝ) :
    HasDerivAt (lowFrequencyAmplitudeReferenceFirst ell s)
      ((s^2+(physicalRW (multipoleL ell) X:ℂ)+lowFrequencyAmplitudePerturbation ell s X)*
        lowFrequencyAmplitudeReference ell s X) X := by
  have hr : (exteriorRho X:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one (exterior_rho_gt_one X)))
  have hy := low_frequency_amplitude_envelope_ne_zero ell hs
    (lt_trans zero_lt_one (exterior_rho_gt_one X))
  apply (low_frequency_amplitude_reference_first_derivative ell s X).congr_deriv
  rw [←low_frequency_amplitude_residual_envelope_identity ell s (exteriorRho X:ℂ) hr]
  dsimp [lowFrequencyAmplitudePerturbation,lowFrequencyAmplitudeReference]
  field_simp [hy]
  ring

noncomputable def lowFrequencyAmplitudeActualRatio (ell : ℕ) (σ : ℝ) (s : ℂ) (X : ℝ) : ℂ :=
  s^ell*ContinuedUP.value .axial ell σ s X/lowFrequencyAmplitudeReference ell s X

noncomputable def lowFrequencyAmplitudeActualFlux (ell : ℕ) (σ : ℝ) (s : ℂ) (X : ℝ) : ℂ :=
  lowFrequencyAmplitudeReference ell s X*(s^ell*ContinuedUP.first .axial ell σ s X)-
    s^ell*ContinuedUP.value .axial ell σ s X*lowFrequencyAmplitudeReferenceFirst ell s X

/-- Actual unchanged UP in the comparison frame; both state rows are used. -/
theorem low_frequency_amplitude_actual_ratio_derivative (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℝ) {s : ℂ} (hs : lowFrequencyAmplitudeSector ell s) (X : ℝ) :
    HasDerivAt (lowFrequencyAmplitudeActualRatio ell σ s)
      (lowFrequencyAmplitudeActualFlux ell σ s X/(lowFrequencyAmplitudeReference ell s X)^2) X := by
  have hn := low_frequency_amplitude_reference_ne_zero ell hs X
  have hu := (ContinuedUP.value_hasDerivAt .axial ell hell σ s X).const_mul (s^ell)
  have hm := (hasDerivAt_inv hn).comp X (low_frequency_amplitude_reference_derivative ell s X)
  have h := hu.mul hm
  convert h using 1
  dsimp [lowFrequencyAmplitudeActualFlux,Function.comp_apply]
  field_simp [hn]
  ring

theorem low_frequency_amplitude_actual_flux_derivative (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℝ) {s : ℂ} (hs : lowFrequencyAmplitudeSector ell s) (X : ℝ) :
    HasDerivAt (lowFrequencyAmplitudeActualFlux ell σ s)
      (-lowFrequencyAmplitudePerturbation ell s X*(lowFrequencyAmplitudeReference ell s X)^2*
        lowFrequencyAmplitudeActualRatio ell σ s X) X := by
  have hn := low_frequency_amplitude_reference_ne_zero ell hs X
  have hu := (ContinuedUP.value_hasDerivAt .axial ell hell σ s X).const_mul (s^ell)
  have hj := (ContinuedUP.first_hasDerivAt .axial ell hell σ s X).const_mul (s^ell)
  have h := ((low_frequency_amplitude_reference_derivative ell s X).mul hj).sub
    (hu.mul (low_frequency_amplitude_reference_corrected_ode ell hs X))
  convert h using 1
  dsimp [lowFrequencyAmplitudeActualRatio]
  simp only [physicalPotential]
  field_simp [hn]
  ring

/-- The genuine physical comparison integrand has an s-uniform first-moment
majorant. The frequency cone concerns s only, never the desired amplitude. -/
theorem low_frequency_amplitude_comparison_kernel_bound (ell : ℕ) {s : ℂ}
    (hs : lowFrequencyAmplitudeSector ell s) {X Y : ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y) :
    ‖lowFrequencyAmplitudeKernel ell s X Y*lowFrequencyAmplitudePerturbation ell s Y‖ ≤
      (8*lowFrequencyAmplitudeResidualConstant ell)*Y*(exteriorRho Y-1)/exteriorRho Y^4 := by
  have hr := exterior_rho_gt_one Y
  have hY0 : 0 ≤ Y := hX.trans hXY
  have hrm : 0 ≤ exteriorRho Y-1 := by linarith
  have hrp : 0 < exteriorRho Y := by linarith
  have hB : 0 ≤ lowFrequencyAmplitudeResidualConstant ell := by
    dsimp [lowFrequencyAmplitudeResidualConstant]; positivity
  rw [norm_mul]
  have hk := low_frequency_amplitude_kernel_bound ell hs X Y
  rw [max_eq_left (sub_nonneg.mpr hXY)] at hk
  have hk' : ‖lowFrequencyAmplitudeKernel ell s X Y‖ ≤ 4*Y := by linarith
  exact (mul_le_mul hk' (low_frequency_amplitude_perturbation_bound ell hs Y)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem low_frequency_amplitude_comparison_majorant_integrable (ell : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun Y => (8*lowFrequencyAmplitudeResidualConstant ell)*Y*
      (exteriorRho Y-1)/exteriorRho Y^4) (Ioi a) := by
  simpa only [mul_div_assoc,mul_assoc] using
    (low_frequency_amplitude_residual_first_moment ha).const_mul (8*lowFrequencyAmplitudeResidualConstant ell)

end RWZ
