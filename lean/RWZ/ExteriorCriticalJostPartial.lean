import RWZ.ExteriorCriticalJostMass

namespace RWZ.ExteriorJost
open Real Complex Set Filter MeasureTheory
open scoped Topology

theorem point_envelope_bound {z : ℂ} {W : ℝ → ℂ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hW : Integrable W) (hc : Continuous W)
    {u X : ℝ} (hu : u ≤ X) :
    ‖envelope W z u‖ ≤ Real.exp (pastMass W X/‖z‖) :=
  ((envelope_control hz hz0 hW hc).2 u).trans
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (point_mass_mono hW hu) (norm_nonneg _)))

/-- The actual local mass replaces the full-line mass in the value error. -/
theorem point_envelope_error {z : ℂ} {W : ℝ → ℂ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hW : Integrable W) (hc : Continuous W) (X : ℝ) :
    ‖envelope W z X-1‖ ≤
      (Real.exp (pastMass W X/‖z‖)/‖z‖)*pastMass W X := by
  let A := Real.exp (pastMass W X/‖z‖)
  have hi := envelope_integrand_integrable hz hz0 hW hc X
  have hb (u : ℝ) (hu : u ≤ X) :
      ‖complexHorizonKernel z X u*W u*envelope W z u‖ ≤ (A/‖z‖)*‖W u‖ := by
    rw [norm_mul,norm_mul]
    calc
      _ ≤ ((1/‖z‖)*‖W u‖)*A := mul_le_mul
        (mul_le_mul_of_nonneg_right (complex_horizon_kernel_bound hz hz0 X u) (norm_nonneg _))
        (point_envelope_bound hz hz0 hW hc hu) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [envelope_equation hz hz0 hW hc X,add_sub_cancel_left]
  have he : (∫ u in Iic X, complexHorizonKernel z X u*W u*envelope W z u) =
      ∫ u, complexHorizonKernel z X u*W u*envelope W z u :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
      rw [complex_horizon_kernel_right z (le_of_lt (lt_of_not_ge hu))]
      ring)
  rw [←he]
  calc
    _ ≤ ∫ u in Iic X, ‖complexHorizonKernel z X u*W u*envelope W z u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in Iic X, (A/‖z‖)*‖W u‖ := by
      apply integral_mono_ae hi.norm.integrableOn (hW.norm.const_mul _).integrableOn
      filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
      exact hb u hu
    _ = _ := by
      rw [integral_const_mul]
      simp only [A,pastMass,GreenKernel.Volt.partialMass,abs_of_nonneg (norm_nonneg _)]

/-- Both normalized rows use the same pointwise mass, not exp(full mass). -/
theorem point_flux_bound {z : ℂ} {W : ℝ → ℂ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hW : Integrable W) (hc : Continuous W) (X : ℝ) :
    ‖flux W z X‖ ≤ Real.exp (pastMass W X/‖z‖)*pastMass W X := by
  let A := Real.exp (pastMass W X/‖z‖)
  have hm : AEStronglyMeasurable
      (fun u : ℝ => Complex.exp (-2*z*(X-u:ℝ))*density W z u) (volume.restrict (Iic X)) :=
    (((show Continuous (fun u : ℝ => Complex.exp (-2*z*(X-u:ℝ))) by fun_prop).mul
      (density_continuous hz hz0 hW hc)).aestronglyMeasurable).restrict
  have hb (u : ℝ) (hu : u ≤ X) :
      ‖Complex.exp (-2*z*(X-u:ℝ))*density W z u‖ ≤ A*‖W u‖ := by
    rw [norm_mul,density,norm_mul]
    calc
      _ ≤ 1*(‖W u‖*A) := mul_le_mul
        (complex_horizon_damping_bound hz (sub_nonneg.mpr hu))
        (mul_le_mul_of_nonneg_left (point_envelope_bound hz hz0 hW hc hu) (norm_nonneg _))
        (by positivity) (by norm_num)
      _ = _ := by ring
  have hi := (hW.norm.integrableOn.const_mul A).mono' hm (by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
    exact hb u hu)
  rw [←flux_integral]
  calc
    _ ≤ ∫ u in Iic X, ‖Complex.exp (-2*z*(X-u:ℝ))*density W z u‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ u in Iic X, A*‖W u‖ := by
      apply integral_mono_ae hi.norm (hW.norm.integrableOn.const_mul A)
      filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
      exact hb u hu
    _ = _ := by
      rw [integral_const_mul]
      simp only [A,pastMass,GreenKernel.Volt.partialMass,abs_of_nonneg (norm_nonneg _)]

theorem point_normalized_state_error {z : ℂ} {W : ℝ → ℂ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hW : Integrable W) (hc : Continuous W) (X : ℝ) :
    ‖envelope W z X-1‖ ≤ Real.exp (pastMass W X/‖z‖)*(pastMass W X/‖z‖) ∧
      ‖envelope W z X+flux W z X/z-1‖ ≤
        2*Real.exp (pastMass W X/‖z‖)*(pastMass W X/‖z‖) := by
  have hv := point_envelope_error hz hz0 hW hc X
  have hp := point_flux_bound hz hz0 hW hc X
  have hv' : ‖envelope W z X-1‖ ≤ Real.exp (pastMass W X/‖z‖)*(pastMass W X/‖z‖) := by
    simpa only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hv
  constructor
  · exact hv'
  · have ht : ‖envelope W z X+flux W z X/z-1‖ ≤
        ‖envelope W z X-1‖+‖flux W z X/z‖ := by
      convert norm_add_le (envelope W z X-1) (flux W z X/z) using 1 <;> ring
    rw [norm_div] at ht
    have hp' := div_le_div_of_nonneg_right hp (norm_nonneg z)
    have hp'' : ‖flux W z X‖/‖z‖ ≤ Real.exp (pastMass W X/‖z‖)*(pastMass W X/‖z‖) := by
      simpa only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hp'
    exact ht.trans ((add_le_add hv' hp'').trans_eq (by ring))

end RWZ.ExteriorJost
