import RWZ.BesselMatchAction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Finite-interval actual variation of constants, DLMF1.13.10. Both actual
state rows and source +F are derived by FTC and the actual W=-2d.
This does not assume a perturbed physical equation or a Volterra identity. -/
namespace RWZ
open Complex Filter Set MeasureTheory intervalIntegral
open scoped Topology

noncomputable def besselMatchFiniteAction (upper : Bool) (F : ℝ → ℂ) (a s : ℝ) : ℂ :=
  (besselMatchRayColumn false upper s * (∫ t in a..s, besselMatchRayColumn true upper t * F t) -
    besselMatchRayColumn true upper s * (∫ t in a..s, besselMatchRayColumn false upper t * F t)) /
      (2 * besselBoundsDirection upper)

noncomputable def besselMatchFiniteFirst (upper : Bool) (F : ℝ → ℂ) (a s : ℝ) : ℂ :=
  (besselMatchRayFirst false upper s * (∫ t in a..s, besselMatchRayColumn true upper t * F t) -
    besselMatchRayFirst true upper s * (∫ t in a..s, besselMatchRayColumn false upper t * F t)) /
      (2 * besselBoundsDirection upper)

theorem bessel_match_source_interval_integrable (b upper : Bool) {F : ℝ → ℂ}
    (hf : ContinuousOn F (Ioi 0)) {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    IntervalIntegrable (fun t => besselMatchRayColumn b upper t * F t) volume a s := by
  have hc := (bessel_match_ray_column_continuousOn b upper).mul hf
  apply ContinuousOn.intervalIntegrable (hc.mono _)
  intro t ht
  change min a s ≤ t ∧ t ≤ max a s at ht
  exact lt_of_lt_of_le (lt_min ha hs) ht.1

theorem bessel_match_source_integral_hasDerivAt (b upper : Bool) {F : ℝ → ℂ}
    (hf : ContinuousOn F (Ioi 0)) {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    HasDerivAt (fun x => ∫ t in a..x, besselMatchRayColumn b upper t * F t)
      (besselMatchRayColumn b upper s * F s) s := by
  have hc := (bessel_match_ray_column_continuousOn b upper).mul hf
  exact integral_hasDerivAt_right (bessel_match_source_interval_integrable b upper hf ha hs)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi s hs)
    (hc.continuousAt (isOpen_Ioi.mem_nhds hs))

theorem bessel_match_finite_action_hasDerivAt (upper : Bool) {F : ℝ → ℂ}
    (hf : ContinuousOn F (Ioi 0)) {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    HasDerivAt (besselMatchFiniteAction upper F a) (besselMatchFiniteFirst upper F a s) s := by
  have hP := bessel_match_ray_column_hasDerivAt false upper hs
  have hU := bessel_match_ray_column_hasDerivAt true upper hs
  have hIP := bessel_match_source_integral_hasDerivAt false upper hf ha hs
  have hIU := bessel_match_source_integral_hasDerivAt true upper hf ha hs
  apply (((hP.mul hIU).sub (hU.mul hIP)).div_const (2 * besselBoundsDirection upper)).congr_deriv
  dsimp [besselMatchFiniteFirst]
  ring

theorem bessel_match_finite_first_hasDerivAt (upper : Bool) {F : ℝ → ℂ}
    (hf : ContinuousOn F (Ioi 0)) {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    HasDerivAt (besselMatchFiniteFirst upper F a)
      (besselMatchComparisonCoefficient s * besselMatchFiniteAction upper F a s + F s) s := by
  have hP := bessel_match_ray_first_hasDerivAt false upper hs
  have hU := bessel_match_ray_first_hasDerivAt true upper hs
  have hIP := bessel_match_source_integral_hasDerivAt false upper hf ha hs
  have hIU := bessel_match_source_integral_hasDerivAt true upper hf ha hs
  apply (((hP.mul hIU).sub (hU.mul hIP)).div_const (2 * besselBoundsDirection upper)).congr_deriv
  have hW := bessel_match_ray_wronskian upper hs
  have hd := bessel_match_direction_ne_zero upper
  dsimp [besselMatchFiniteAction]
  field_simp
  linear_combination -(F s) * hW

/-- The integral of the actual parameter Green kernel is the FTC action. -/
theorem bessel_match_finite_kernel_integral_identity (upper : Bool) {F : ℝ → ℂ}
    (hf : ContinuousOn F (Ioi 0)) {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    (∫ t in a..s, besselMatchPathKernel upper s t * F t) = besselMatchFiniteAction upper F a s := by
  have hP := bessel_match_source_interval_integrable false upper hf ha hs
  have hU := bessel_match_source_interval_integrable true upper hf ha hs
  have hfun : (fun t => besselMatchPathKernel upper s t * F t) =
      (fun t => (besselMatchRayColumn false upper s * (besselMatchRayColumn true upper t * F t) -
        besselMatchRayColumn true upper s * (besselMatchRayColumn false upper t * F t)) /
          (2 * besselBoundsDirection upper)) := by
    funext t
    unfold besselMatchPathKernel besselMatchKernel besselMatchRayColumn
    field_simp
    ring
  rw [hfun, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (hU.const_mul _) (hP.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rfl

/-- Actual finite Volterra right inverse with the positive source convention. -/
theorem bessel_match_finite_action_ode (upper : Bool) {F : ℝ → ℂ}
    (hf : ContinuousOn F (Ioi 0)) {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    deriv (deriv (besselMatchFiniteAction upper F a)) s =
      besselMatchComparisonCoefficient s * besselMatchFiniteAction upper F a s + F s := by
  have heq : deriv (besselMatchFiniteAction upper F a) =ᶠ[𝓝 s] besselMatchFiniteFirst upper F a := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx
    exact (bessel_match_finite_action_hasDerivAt upper hf ha hx).deriv
  exact heq.deriv_eq.trans (bessel_match_finite_first_hasDerivAt upper hf ha hs).deriv

/-- The actual kernel action starts with zero value and derivative at the cutoff. -/
theorem bessel_match_finite_zero_initial (upper : Bool) {F : ℝ → ℂ}
    (hf : ContinuousOn F (Ioi 0)) {a : ℝ} (ha : 0 < a) :
    besselMatchFiniteAction upper F a a = 0 ∧ deriv (besselMatchFiniteAction upper F a) a = 0 := by
  rw [(bessel_match_finite_action_hasDerivAt upper hf ha ha).deriv]
  simp [besselMatchFiniteAction, besselMatchFiniteFirst]

end RWZ
