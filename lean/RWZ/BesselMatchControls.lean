import RWZ.BesselMatchVolterra

/-! Hostile exact source/orientation/Jacobian/singularity controls. These
share the Lean kernel; no independent numerical certification is claimed. -/
namespace RWZ
open Complex Filter Set MeasureTheory
open scoped Topology Real

/-- A planted free pair P=1,U=-2s has W=-2 and exact causal kernel s-t. -/
theorem bessel_match_control_free_pair (s t : ℂ) :
    ((1 * (-2 * t) - (-2 * s) * 1) / (2 : ℂ)) = s - t := by ring

/-- Reversing the source derivative fails for the actual Bessel kernel. -/
theorem bessel_match_control_rejects_source_sign (upper : Bool) :
    -besselMatchPathKernelFirst upper 1 1 ≠ 1 := by
  rw [bessel_match_path_first_diagonal upper (by norm_num)]
  norm_num

/-- Omitting the actual path Jacobian leaves derivative d, rather than1. -/
theorem bessel_match_control_raw_path_derivative (upper : Bool) :
    deriv (fun s : ℝ => besselMatchKernel (besselBoundsDirection upper * (s : ℂ))
      (besselBoundsDirection upper)) 1 = besselBoundsDirection upper := by
  have h := ((bessel_match_kernel_hasDerivAt (bessel_match_ray_slit upper (by norm_num : (0 : ℝ) < 1))
    (besselBoundsDirection upper)).comp (1 : ℂ)
      ((hasDerivAt_id (1 : ℂ)).const_mul (besselBoundsDirection upper))).comp_ofReal
  have hh : besselMatchKernelFirst (besselBoundsDirection upper) (besselBoundsDirection upper) = 1 :=
    bessel_match_kernel_first_diagonal (by simpa using bessel_match_ray_slit upper (by norm_num : (0 : ℝ) < 1))
  simpa only [Complex.ofReal_one, mul_one, hh, one_mul, Function.comp_apply, id_eq] using h.deriv

theorem bessel_match_control_rejects_missing_jacobian (upper : Bool) :
    deriv (fun s : ℝ => besselMatchKernel (besselBoundsDirection upper * (s : ℂ))
      (besselBoundsDirection upper)) 1 ≠ 1 := by
  rw [bessel_match_control_raw_path_derivative]
  intro h
  have him := congrArg Complex.im h
  cases upper <;> norm_num [besselBoundsDirection] at him

/-- The raw perturbation weight is not integrable at zero: the actual
regular-column weight is essential for the proved operator estimate. -/
theorem bessel_match_control_rejects_unweighted_origin :
    ¬ IntegrableOn (fun t : ℝ => 1 / (t * Real.sqrt t)) (Ioc 0 1) := by
  intro h
  have hrpow : IntegrableOn (fun t : ℝ => t ^ (-3 / 2 : ℝ)) (Ioo 0 1) := by
    apply (h.mono_set (fun _ ht => ⟨ht.1, ht.2.le⟩)).congr_fun _ measurableSet_Ioo
    intro t ht
    exact bessel_match_large_weight_rpow ht.1
  have hb := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mp hrpow
  norm_num at hb

/-- Keeping the origin t^-1/2 majorant to infinity would also fail. -/
theorem bessel_match_control_rejects_wrong_infinity_power :
    ¬ IntegrableOn (fun t : ℝ => 1 / Real.sqrt t) (Ioi 1) := by
  intro h
  have hrpow : IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ)) (Ioi 1) := by
    apply h.congr_fun _ measurableSet_Ioi
    intro t ht
    have ht' : 1 < t := ht
    exact bessel_match_small_weight_rpow (by linarith only [ht'])
  have hb := (integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 1)).mp hrpow
  norm_num at hb

/-- Positive control for the actual stitched L1 norm. -/
theorem bessel_match_control_majorant_exact :
    (∫ t : ℝ in Ioi 0, besselMatchMajorant t) = 4 := bessel_match_majorant_integral

#print axioms bessel_match_actual_wronskian
#print axioms bessel_match_kernel_first_diagonal
#print axioms bessel_match_actual_local_rows
#print axioms bessel_match_actual_weighted_kernel
#print axioms bessel_match_majorant_integral
#print axioms bessel_match_actual_action_integrable_bound
#print axioms bessel_match_actual_nu_action_bound
#print axioms bessel_match_finite_action_ode
#print axioms bessel_match_finite_kernel_integral_identity
#print axioms bessel_match_control_rejects_source_sign
#print axioms bessel_match_control_rejects_missing_jacobian
#print axioms bessel_match_control_rejects_unweighted_origin
#print axioms bessel_match_control_rejects_wrong_infinity_power

end RWZ
