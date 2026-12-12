import RWZ.LowFrequencyAmplitudePolynomial

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_tortoise_upper (X : ℝ) : X ≤ 2*exteriorRho X := by
  have hr := exterior_rho_gt_one X
  have he := exterior_inverse X
  have hl := Real.log_le_self (show 0 ≤ exteriorRho X-1 by linarith)
  dsimp [tortoise] at he
  linarith

theorem low_frequency_amplitude_tail_primitive (X : ℝ) :
    HasDerivAt (fun Y => -(exteriorRho Y)⁻¹)
      ((exteriorRho X-1)/exteriorRho X^3) X := by
  have hr : exteriorRho X ≠ 0 := ne_of_gt (lt_trans zero_lt_one (exterior_rho_gt_one X))
  convert ((exterior_rho_derivative X).inv hr).neg using 1
  field_simp [hr]
  ring_nf
  simp

theorem low_frequency_amplitude_tail_integrable (a : ℝ) :
    IntegrableOn (fun X => (exteriorRho X-1)/exteriorRho X^3) (Ioi a) := by
  apply integrableOn_Ioi_deriv_of_nonneg' (fun X _ => low_frequency_amplitude_tail_primitive X)
  · intro X _
    have hr := exterior_rho_gt_one X
    exact div_nonneg (by linarith) (pow_pos (by linarith) _).le
  · simpa only [pow_one,neg_zero] using (static_infinity_rho_inv_limit 1 (by decide)).neg

/-- The actual radial F/r^3 residual has a finite first tortoise moment.
No small-frequency factor 1/|s| is lost in this estimate. -/
theorem low_frequency_amplitude_residual_first_moment {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun X => X*(exteriorRho X-1)/exteriorRho X^4) (Ioi a) := by
  have hc : Continuous (fun X => X*(exteriorRho X-1)/exteriorRho X^4) := by
    apply (continuous_id.mul (exterior_rho_continuous.sub continuous_const)).div
      (exterior_rho_continuous.pow 4)
    intro X
    exact pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one (exterior_rho_gt_one X)))
  apply ((low_frequency_amplitude_tail_integrable a).const_mul 2).mono' hc.aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
  have hr := exterior_rho_gt_one X
  have hX0 : 0 ≤ X := ha.trans hX.le
  have hrm : 0 ≤ exteriorRho X-1 := by linarith
  have hrp : 0 < exteriorRho X := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (mul_nonneg hX0 hrm) (pow_pos hrp _).le)]
  calc
    _ ≤ (2*exteriorRho X)*(exteriorRho X-1)/exteriorRho X^4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (low_frequency_amplitude_tortoise_upper X) hrm) (pow_pos hrp _).le
    _ = _ := by
      field_simp [hrp.ne']
      ring

end RWZ
