import RWZ.BesselMatchWeightedKernel

/-! Real parameter Green propagator on both actual imaginary rays.
For d=+-i, the Cauchy kernel is G(ds,dt)/d. This Jacobian is retained. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

noncomputable def besselMatchRayColumn (b upper : Bool) (s : ℝ) : ℂ :=
  besselMatchColumn b (besselBoundsDirection upper * (s : ℂ))

noncomputable def besselMatchRayFirst (b upper : Bool) (s : ℝ) : ℂ :=
  deriv (besselMatchColumn b) (besselBoundsDirection upper * (s : ℂ)) * besselBoundsDirection upper

noncomputable def besselMatchComparisonCoefficient (s : ℝ) : ℂ :=
  -1 + 3 / (4 * (s : ℂ) ^ 2)

theorem bessel_match_direction_ne_zero (upper : Bool) : besselBoundsDirection upper ≠ 0 := by
  intro h
  have hn := bessel_bounds_direction_norm upper
  rw [h, norm_zero] at hn
  norm_num at hn

theorem bessel_match_ray_column_hasDerivAt (b upper : Bool) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (besselMatchRayColumn b upper) (besselMatchRayFirst b upper s) s := by
  simpa only [besselMatchRayColumn, besselMatchRayFirst, Function.comp_apply, id_eq, mul_one] using
    (((bessel_match_column_analytic b _ (bessel_match_ray_slit upper hs)).differentiableAt.hasDerivAt).comp
      (s : ℂ) ((hasDerivAt_id (s : ℂ)).const_mul (besselBoundsDirection upper))).comp_ofReal

theorem bessel_match_comparison_coefficient (upper : Bool) {s : ℝ} (_hs : 0 < s) :
    (1 + 3 / (4 * (besselBoundsDirection upper * (s : ℂ)) ^ 2)) * besselBoundsDirection upper ^ 2 =
      besselMatchComparisonCoefficient s := by
  rw [mul_pow, bessel_bounds_direction_sq]
  unfold besselMatchComparisonCoefficient
  field_simp
  ring

theorem bessel_match_ray_first_hasDerivAt (b upper : Bool) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (besselMatchRayFirst b upper)
      (besselMatchComparisonCoefficient s * besselMatchRayColumn b upper s) s := by
  have hA := (bessel_match_column_analytic b).deriv
  have h := (((hA _ (bessel_match_ray_slit upper hs)).differentiableAt.hasDerivAt).comp
    (s : ℂ) ((hasDerivAt_id (s : ℂ)).const_mul (besselBoundsDirection upper))).comp_ofReal
  rw [bessel_match_column_ode b (bessel_match_ray_slit upper hs)] at h
  convert h.mul_const (besselBoundsDirection upper) using 1
  rw [← bessel_match_comparison_coefficient upper hs]
  unfold besselMatchRayColumn
  ring

theorem bessel_match_ray_wronskian (upper : Bool) {s : ℝ} (hs : 0 < s) :
    besselMatchRayColumn false upper s * besselMatchRayFirst true upper s -
      besselMatchRayFirst false upper s * besselMatchRayColumn true upper s =
        -2 * besselBoundsDirection upper := by
  have h := bessel_match_actual_wronskian (bessel_match_ray_slit upper hs)
  unfold besselMatchRayColumn besselMatchRayFirst
  linear_combination besselBoundsDirection upper * h

noncomputable def besselMatchPathKernel (upper : Bool) (s t : ℝ) : ℂ :=
  besselMatchKernel (besselBoundsDirection upper * (s : ℂ)) (besselBoundsDirection upper * (t : ℂ)) /
    besselBoundsDirection upper

noncomputable def besselMatchPathKernelFirst (upper : Bool) (s t : ℝ) : ℂ :=
  besselMatchKernelFirst (besselBoundsDirection upper * (s : ℂ)) (besselBoundsDirection upper * (t : ℂ))

noncomputable def besselMatchPathRow (first upper : Bool) (s t : ℝ) : ℂ :=
  if first then besselMatchPathKernelFirst upper s t else besselMatchPathKernel upper s t

theorem bessel_match_path_row_norm (first upper : Bool) (s t : ℝ) :
    ‖besselMatchPathRow first upper s t‖ =
      ‖besselMatchKernelRow first (besselBoundsDirection upper * (s : ℂ))
        (besselBoundsDirection upper * (t : ℂ))‖ := by
  cases first
  · simp [besselMatchPathRow, besselMatchPathKernel, besselMatchKernelRow, norm_div,
      bessel_bounds_direction_norm]
  · rfl

theorem bessel_match_path_kernel_hasDerivAt (upper : Bool) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    HasDerivAt (fun x => besselMatchPathKernel upper x t) (besselMatchPathKernelFirst upper s t) s := by
  have h := (((bessel_match_kernel_hasDerivAt (bessel_match_ray_slit upper hs)
    (besselBoundsDirection upper * (t : ℂ))).comp (s : ℂ)
      ((hasDerivAt_id (s : ℂ)).const_mul (besselBoundsDirection upper))).comp_ofReal).div_const
        (besselBoundsDirection upper)
  simpa only [besselMatchPathKernel, besselMatchPathKernelFirst, Function.comp_apply, id_eq, mul_one,
    mul_div_cancel_right₀ _ (bessel_match_direction_ne_zero upper)] using h

theorem bessel_match_path_first_hasDerivAt (upper : Bool) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    HasDerivAt (fun x => besselMatchPathKernelFirst upper x t)
      (besselMatchComparisonCoefficient s * besselMatchPathKernel upper s t) s := by
  have h := ((bessel_match_kernel_first_hasDerivAt (bessel_match_ray_slit upper hs)
    (besselBoundsDirection upper * (t : ℂ))).comp (s : ℂ)
      ((hasDerivAt_id (s : ℂ)).const_mul (besselBoundsDirection upper))).comp_ofReal
  convert h using 1
  rw [← bessel_match_comparison_coefficient upper hs]
  unfold besselMatchPathKernel
  field_simp [bessel_match_direction_ne_zero upper]
  ring

theorem bessel_match_path_diagonal (upper : Bool) (s : ℝ) : besselMatchPathKernel upper s s = 0 := by
  simp [besselMatchPathKernel, bessel_match_kernel_diagonal]

theorem bessel_match_path_first_diagonal (upper : Bool) {s : ℝ} (hs : 0 < s) :
    besselMatchPathKernelFirst upper s s = 1 :=
  bessel_match_kernel_first_diagonal (bessel_match_ray_slit upper hs)

end RWZ
