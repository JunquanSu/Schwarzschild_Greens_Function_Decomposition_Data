import RWZ.BesselPerturbation

/-! Actual origin-integrable Green action FTC. Integrability is proved
from the actual regular/singular Bessel columns before differentiating.
The source estimate is explicit; no selected solution is assumed. -/
namespace RWZ
open Complex Filter Set MeasureTheory intervalIntegral
open scoped Topology

noncomputable def besselPerturbationGreenRow (first upper : Bool) (F : ℝ → ℂ) (s : ℝ) : ℂ :=
  ∫ t : ℝ in Ioc 0 s, besselMatchPathRow first upper s t * F t

noncomputable def besselPerturbationCoefficientIntegral (b upper : Bool) (F : ℝ → ℂ) (s : ℝ) : ℂ :=
  ∫ t : ℝ in Ioc 0 s, besselMatchRayColumn b upper t * F t

theorem bessel_perturbation_regular_le_dual {t : ℝ} (ht : 0 < t) :
    besselMatchWeight false t ≤ besselMatchDualWeight false t := by
  by_cases ht1 : t ≤ 1
  · have h := bessel_match_weight_cross false ht ht1
    simpa [besselMatchWeight, besselMatchDualWeight] using h
  · simp [besselMatchWeight, besselMatchDualWeight, ht1]

theorem bessel_perturbation_column_forcing_bound (b upper : Bool) {F : ℝ → ℂ} {Y : ℝ}
    (_hY : 0 ≤ Y) (hF : ∀ t, 0 < t → ‖F t‖ ≤ Y * (besselMatchWeight false t / (t * Real.sqrt t)))
    {t : ℝ} (ht : 0 < t) :
    ‖besselMatchRayColumn b upper t * F t‖ ≤ (besselMatchColumnConstant * Y) * besselMatchMajorant t := by
  have hcol : ‖besselMatchRayColumn b upper t‖ ≤ besselMatchColumnConstant * besselMatchDualWeight false t := by
    have h := bessel_match_actual_ray_columns upper ht
    cases b
    · exact h.1.trans (mul_le_mul_of_nonneg_left (bessel_perturbation_regular_le_dual ht)
        bessel_match_column_constant_bounds.2.2.2)
    · exact h.2.2.1
  have hh := mul_le_mul hcol (hF t ht) (norm_nonneg _)
    (mul_nonneg bessel_match_column_constant_bounds.2.2.2 (bessel_match_dual_weight_pos false ht).le)
  rw [norm_mul]
  calc
    _ ≤ (besselMatchColumnConstant * besselMatchDualWeight false t) *
        (Y * (besselMatchWeight false t / (t * Real.sqrt t))) := hh
    _ = (besselMatchColumnConstant * Y) * (besselMatchDualWeight false t *
        (besselMatchWeight false t / (t * Real.sqrt t))) := by ring
    _ = _ := by rw [bessel_match_majorant_identity ht]

theorem bessel_perturbation_coefficient_integrable (b upper : Bool) {F : ℝ → ℂ} {Y s : ℝ}
    (hY : 0 ≤ Y) (hFc : ContinuousOn F (Ioi 0))
    (hF : ∀ t, 0 < t → ‖F t‖ ≤ Y * (besselMatchWeight false t / (t * Real.sqrt t))) :
    IntegrableOn (fun t => besselMatchRayColumn b upper t * F t) (Ioc 0 s) := by
  have hc := (bessel_match_ray_column_continuousOn b upper).mul hFc
  apply ((bessel_match_majorant_integrable.mono_set (fun _ ht => ht.1)).const_mul
    (besselMatchColumnConstant * Y)).mono'
  · exact (hc.mono (fun _ ht => ht.1)).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact bessel_perturbation_column_forcing_bound b upper hY hF ht.1

theorem bessel_perturbation_coefficient_hasDerivAt (b upper : Bool) {F : ℝ → ℂ} {Y s : ℝ}
    (hY : 0 ≤ Y) (hFc : ContinuousOn F (Ioi 0))
    (hF : ∀ t, 0 < t → ‖F t‖ ≤ Y * (besselMatchWeight false t / (t * Real.sqrt t))) (hs : 0 < s) :
    HasDerivAt (besselPerturbationCoefficientIntegral b upper F)
      (besselMatchRayColumn b upper s * F s) s := by
  have hc := (bessel_match_ray_column_continuousOn b upper).mul hFc
  have hi : IntervalIntegrable (fun t => besselMatchRayColumn b upper t * F t) volume 0 s := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le]
    exact bessel_perturbation_coefficient_integrable b upper hY hFc hF
  have h := integral_hasDerivAt_right hi (hc.stronglyMeasurableAtFilter isOpen_Ioi s hs)
    (hc.continuousAt (isOpen_Ioi.mem_nhds hs))
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx
  exact (intervalIntegral.integral_of_le hx.le).symm

/-- Exact factorization of both actual origin Green rows by integrable coefficients. -/
theorem bessel_perturbation_green_factor (first upper : Bool) {F : ℝ → ℂ} {Y s : ℝ}
    (hY : 0 ≤ Y) (hFc : ContinuousOn F (Ioi 0))
    (hF : ∀ t, 0 < t → ‖F t‖ ≤ Y * (besselMatchWeight false t / (t * Real.sqrt t))) :
    besselPerturbationGreenRow first upper F s =
      ((if first then besselMatchRayFirst false upper s else besselMatchRayColumn false upper s) *
        besselPerturbationCoefficientIntegral true upper F s -
      (if first then besselMatchRayFirst true upper s else besselMatchRayColumn true upper s) *
        besselPerturbationCoefficientIntegral false upper F s) / (2 * besselBoundsDirection upper) := by
  have hP := bessel_perturbation_coefficient_integrable false upper hY hFc hF (s := s)
  have hU := bessel_perturbation_coefficient_integrable true upper hY hFc hF (s := s)
  have hfun : (fun t => besselMatchPathRow first upper s t * F t) =
      (fun t => ((if first then besselMatchRayFirst false upper s else besselMatchRayColumn false upper s) *
        (besselMatchRayColumn true upper t * F t) -
      (if first then besselMatchRayFirst true upper s else besselMatchRayColumn true upper s) *
        (besselMatchRayColumn false upper t * F t)) / (2 * besselBoundsDirection upper)) := by
    funext t
    cases first <;> unfold besselMatchPathRow besselMatchPathKernel besselMatchPathKernelFirst
      besselMatchKernel besselMatchKernelFirst besselMatchRayColumn besselMatchRayFirst <;>
      simp only [if_true, Bool.false_eq_true, if_false] <;>
      field_simp [bessel_match_direction_ne_zero upper] <;> ring
  unfold besselPerturbationGreenRow besselPerturbationCoefficientIntegral
  rw [hfun, MeasureTheory.integral_div, MeasureTheory.integral_sub (hU.const_mul _) (hP.const_mul _), MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]

/-- The first actual endpoint-action derivative, with no differentiated O term. -/
theorem bessel_perturbation_green_hasDerivAt (upper : Bool) {F : ℝ → ℂ} {Y s : ℝ}
    (hY : 0 ≤ Y) (hFc : ContinuousOn F (Ioi 0))
    (hF : ∀ t, 0 < t → ‖F t‖ ≤ Y * (besselMatchWeight false t / (t * Real.sqrt t))) (hs : 0 < s) :
    HasDerivAt (besselPerturbationGreenRow false upper F) (besselPerturbationGreenRow true upper F s) s := by
  have hP := bessel_match_ray_column_hasDerivAt false upper hs
  have hU := bessel_match_ray_column_hasDerivAt true upper hs
  have hIP := bessel_perturbation_coefficient_hasDerivAt false upper hY hFc hF hs
  have hIU := bessel_perturbation_coefficient_hasDerivAt true upper hY hFc hF hs
  rw [bessel_perturbation_green_factor true upper hY hFc hF]
  have h := (((hP.mul hIU).sub (hU.mul hIP)).div_const (2 * besselBoundsDirection upper))
  have heq : besselPerturbationGreenRow false upper F = fun x =>
      (besselMatchRayColumn false upper x * besselPerturbationCoefficientIntegral true upper F x -
        besselMatchRayColumn true upper x * besselPerturbationCoefficientIntegral false upper F x) /
          (2 * besselBoundsDirection upper) := by
    funext x
    exact bessel_perturbation_green_factor false upper hY hFc hF
  rw [heq]
  apply h.congr_deriv
  simp only [if_true]
  ring

/-- The actual origin action satisfies the inhomogeneous comparison ODE. -/
theorem bessel_perturbation_green_first_hasDerivAt (upper : Bool) {F : ℝ → ℂ} {Y s : ℝ}
    (hY : 0 ≤ Y) (hFc : ContinuousOn F (Ioi 0))
    (hF : ∀ t, 0 < t → ‖F t‖ ≤ Y * (besselMatchWeight false t / (t * Real.sqrt t))) (hs : 0 < s) :
    HasDerivAt (besselPerturbationGreenRow true upper F)
      (besselMatchComparisonCoefficient s * besselPerturbationGreenRow false upper F s + F s) s := by
  have hP := bessel_match_ray_first_hasDerivAt false upper hs
  have hU := bessel_match_ray_first_hasDerivAt true upper hs
  have hIP := bessel_perturbation_coefficient_hasDerivAt false upper hY hFc hF hs
  have hIU := bessel_perturbation_coefficient_hasDerivAt true upper hY hFc hF hs
  have h := (((hP.mul hIU).sub (hU.mul hIP)).div_const (2 * besselBoundsDirection upper))
  have heq : besselPerturbationGreenRow true upper F = fun x =>
      (besselMatchRayFirst false upper x * besselPerturbationCoefficientIntegral true upper F x -
        besselMatchRayFirst true upper x * besselPerturbationCoefficientIntegral false upper F x) /
          (2 * besselBoundsDirection upper) := by
    funext x
    exact bessel_perturbation_green_factor true upper hY hFc hF
  rw [heq, bessel_perturbation_green_factor false upper hY hFc hF]
  apply h.congr_deriv
  have hW := bessel_match_ray_wronskian upper hs
  have hd := bessel_match_direction_ne_zero upper
  simp only [Bool.false_eq_true, if_false]
  field_simp
  linear_combination -(F s) * hW

end RWZ
