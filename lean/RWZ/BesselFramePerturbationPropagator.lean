import RWZ.BesselFramePerturbationInteraction
import RWZ.BesselFramePerturbationMass

/-! Actual two-column perturbed frame, obtained by the existing ordered
series applied to the actual frame interaction. Both state rows solve the
actual comparison+q equation. No perturbed physical column is assumed. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

noncomputable def besselFramePerturbationCoordinates (a b : ℝ) (q : ℝ → ℂ) (t : ℝ) :
    BesselFramePerturbationState →L[ℂ] BesselFramePerturbationState :=
  propagationSeries (fun u => besselFramePerturbationInteraction a q (b + u)) (t - b)

noncomputable def besselFramePerturbationPropagator (a b : ℝ) (q : ℝ → ℂ) (t : ℝ) :
    BesselFramePerturbationState →L[ℂ] BesselFramePerturbationState :=
  (besselFramePerturbationFrame (besselFramePerturbationPoint a t)).comp
    (besselFramePerturbationCoordinates a b q t)

theorem bessel_frame_perturbation_coordinates_initial (a b : ℝ) (q : ℝ → ℂ) :
    besselFramePerturbationCoordinates a b q b = ContinuousLinearMap.id ℂ BesselFramePerturbationState := by
  simp [besselFramePerturbationCoordinates, propagation_series_initial]

theorem bessel_frame_perturbation_propagator_initial (a b : ℝ) (q : ℝ → ℂ) :
    besselFramePerturbationPropagator a b q b = besselFramePerturbationFrame (besselFramePerturbationPoint a b) := by
  simp [besselFramePerturbationPropagator, bessel_frame_perturbation_coordinates_initial]

theorem bessel_frame_perturbation_coordinates_derivative {a : ℝ} (ha : 0 < a)
    (b : ℝ) {q : ℝ → ℂ} (hq : Continuous q) (v : BesselFramePerturbationState) (t : ℝ) :
    HasDerivAt (fun u => besselFramePerturbationCoordinates a b q u v)
      (besselFramePerturbationInteraction a q t (besselFramePerturbationCoordinates a b q t v)) t := by
  have hA : Continuous (fun u : ℝ => besselFramePerturbationInteraction a q (b + u)) :=
    (bessel_frame_perturbation_interaction_continuous ha hq).comp
    (continuous_const.add continuous_id)
  have h := (propagation_action_derivative hA v (t - b)).scomp t ((hasDerivAt_id t).sub_const b)
  simpa only [besselFramePerturbationCoordinates, add_sub_cancel, one_smul] using h

theorem bessel_frame_perturbation_framed_curve_derivative {a : ℝ} (ha : 0 < a)
    (q : ℝ → ℂ) {c : ℝ → BesselFramePerturbationState} {t : ℝ}
    (hc : HasDerivAt c (besselFramePerturbationInteraction a q t (c t)) t) :
    HasDerivAt (fun u => besselFramePerturbationFrame (besselFramePerturbationPoint a u) (c u))
      (Complex.I * (besselFramePerturbationFrame (besselFramePerturbationPoint a t) (c t)).2,
       Complex.I * (1 + 3 / (4 * besselFramePerturbationPoint a t ^ 2) + q t) *
         (besselFramePerturbationFrame (besselFramePerturbationPoint a t) (c t)).1) t := by
  have hP := bessel_frame_perturbation_path_column_derivative false ha t
  have hU := bessel_frame_perturbation_path_column_derivative true ha t
  have hdP := bessel_frame_perturbation_path_first_derivative false ha t
  have hdU := bessel_frame_perturbation_path_first_derivative true ha t
  have h0 := (hP.mul hc.fst).add (hU.mul hc.snd)
  have h1 := (hdP.mul hc.fst).add (hdU.mul hc.snd)
  have hW := bessel_frame_perturbation_actual_wronskian (bessel_frame_perturbation_point_reflected_slit ha t)
  simp only [bessel_frame_perturbation_frame_apply]
  apply (h0.prodMk h1).congr_deriv
  simp only [bessel_frame_perturbation_interaction_apply, bessel_frame_perturbation_frame_apply,
    Prod.fst, Prod.snd]
  apply Prod.ext
  · dsimp only
    ring
  · dsimp only
    linear_combination -(Complex.I * q t *
      (besselFramePerturbationColumn false (besselFramePerturbationPoint a t) * (c t).1 +
       besselFramePerturbationColumn true (besselFramePerturbationPoint a t) * (c t).2) / 2) * hW

theorem bessel_frame_perturbation_actual_two_row_ode {a : ℝ} (ha : 0 < a)
    (b : ℝ) {q : ℝ → ℂ} (hq : Continuous q) (v : BesselFramePerturbationState) (t : ℝ) :
    HasDerivAt (fun u => besselFramePerturbationPropagator a b q u v)
      (Complex.I * (besselFramePerturbationPropagator a b q t v).2,
       Complex.I * (1 + 3 / (4 * besselFramePerturbationPoint a t ^ 2) + q t) *
         (besselFramePerturbationPropagator a b q t v).1) t :=
  bessel_frame_perturbation_framed_curve_derivative ha q
    (bessel_frame_perturbation_coordinates_derivative ha b hq v t)

theorem bessel_frame_perturbation_actual_relative_error {a b t : ℝ} (ha : 0 < a)
    {q : ℝ → ℂ} (hq : Continuous q) (ht : b ≤ t) :
    ‖besselFramePerturbationCoordinates a b q t - ContinuousLinearMap.id ℂ BesselFramePerturbationState‖ ≤
      Real.exp (besselFramePerturbationMass (fun u => besselFramePerturbationInteraction a q (b + u)) (t - b)) - 1 :=
  bessel_frame_perturbation_propagator_error
    ((bessel_frame_perturbation_interaction_continuous ha hq).comp (continuous_const.add continuous_id))
    (sub_nonneg.mpr ht)

theorem bessel_frame_perturbation_actual_frame_error {a b t : ℝ} (ha : 0 < a)
    {q : ℝ → ℂ} (hq : Continuous q) (ht : b ≤ t) :
    ‖besselFramePerturbationPropagator a b q t - besselFramePerturbationFrame (besselFramePerturbationPoint a t)‖ ≤
      2 * besselFramePerturbationBound a *
        (Real.exp (besselFramePerturbationMass (fun u => besselFramePerturbationInteraction a q (b + u)) (t - b)) - 1) := by
  have heq : besselFramePerturbationPropagator a b q t - besselFramePerturbationFrame (besselFramePerturbationPoint a t) =
      (besselFramePerturbationFrame (besselFramePerturbationPoint a t)).comp
        (besselFramePerturbationCoordinates a b q t - ContinuousLinearMap.id ℂ BesselFramePerturbationState) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [besselFramePerturbationPropagator]
  rw [heq]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  exact mul_le_mul (bessel_frame_perturbation_frame_bound ha t)
    (bessel_frame_perturbation_actual_relative_error ha hq ht) (norm_nonneg _)
    (mul_nonneg (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1).trans (bessel_frame_perturbation_bound_spec ha).1))

theorem bessel_frame_perturbation_actual_inverse_coordinates {a : ℝ} (ha : 0 < a)
    (b : ℝ) (q : ℝ → ℂ) (t : ℝ) (v : BesselFramePerturbationState) :
    besselFramePerturbationInverse (besselFramePerturbationPoint a t)
      (besselFramePerturbationPropagator a b q t v) = besselFramePerturbationCoordinates a b q t v :=
  bessel_frame_perturbation_inverse_left (bessel_frame_perturbation_point_reflected_slit ha t) _

end RWZ
