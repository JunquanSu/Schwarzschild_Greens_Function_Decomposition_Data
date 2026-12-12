import RWZ.BesselAffineFramePerturbationPath

/-! Actual finite-window affine two-column solution. The generator, not the
physical potential, is completed by clamping only for the ordered-series API.
Its actual value and Jacobian are retained throughout the original window. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

noncomputable def besselAffineFrameCompletedInteraction (z0 d : ℂ) (b c : ℝ)
    (q : ℝ → ℂ) (t : ℝ) := besselAffineFrameInteraction z0 d q (max b (min c t))

theorem bessel_affine_frame_completed_continuous (z0 d : ℂ) {b c : ℝ} (hbc : b ≤ c)
    (hs : ∀ t ∈ Icc b c, BesselAffineFrameStrip (besselAffineFramePoint z0 d t))
    {q : ℝ → ℂ} (hq : ContinuousOn q (Icc b c)) :
    Continuous (besselAffineFrameCompletedInteraction z0 d b c q) :=
  (bessel_affine_frame_interaction_continuousOn z0 d
    (fun t ht => bessel_affine_frame_strip_reflected_slit (hs t ht)) hq).comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
    (fun _ => ⟨le_max_left _ _, max_le hbc (min_le_left _ _)⟩)

theorem bessel_affine_frame_completed_eq (z0 d : ℂ) (b c : ℝ) (q : ℝ → ℂ)
    {t : ℝ} (ht : t ∈ Icc b c) :
    besselAffineFrameCompletedInteraction z0 d b c q t = besselAffineFrameInteraction z0 d q t := by
  simp only [besselAffineFrameCompletedInteraction, min_eq_right ht.2, max_eq_right ht.1]

noncomputable def besselAffineFrameCoordinates (z0 d : ℂ) (b c : ℝ) (q : ℝ → ℂ) (t : ℝ) :
    BesselFramePerturbationState →L[ℂ] BesselFramePerturbationState :=
  propagationSeries (fun u => besselAffineFrameCompletedInteraction z0 d b c q (b + u)) (t - b)

noncomputable def besselAffineFramePropagator (z0 d : ℂ) (b c : ℝ) (q : ℝ → ℂ) (t : ℝ) :
    BesselFramePerturbationState →L[ℂ] BesselFramePerturbationState :=
  (besselFramePerturbationFrame (besselAffineFramePoint z0 d t)).comp (besselAffineFrameCoordinates z0 d b c q t)

theorem bessel_affine_frame_coordinates_initial (z0 d : ℂ) (b c : ℝ) (q : ℝ → ℂ) :
    besselAffineFrameCoordinates z0 d b c q b = ContinuousLinearMap.id ℂ BesselFramePerturbationState := by
  simp [besselAffineFrameCoordinates, propagation_series_initial]

theorem bessel_affine_frame_propagator_initial (z0 d : ℂ) (b c : ℝ) (q : ℝ → ℂ) :
    besselAffineFramePropagator z0 d b c q b = besselFramePerturbationFrame (besselAffineFramePoint z0 d b) := by
  simp [besselAffineFramePropagator, bessel_affine_frame_coordinates_initial]

theorem bessel_affine_frame_coordinates_derivative (z0 d : ℂ) {b c : ℝ} (hbc : b ≤ c)
    (hs : ∀ t ∈ Icc b c, BesselAffineFrameStrip (besselAffineFramePoint z0 d t))
    {q : ℝ → ℂ} (hq : ContinuousOn q (Icc b c)) (v : BesselFramePerturbationState)
    {t : ℝ} (ht : t ∈ Icc b c) :
    HasDerivAt (fun u => besselAffineFrameCoordinates z0 d b c q u v)
      (besselAffineFrameInteraction z0 d q t (besselAffineFrameCoordinates z0 d b c q t v)) t := by
  have hA : Continuous (fun u : ℝ => besselAffineFrameCompletedInteraction z0 d b c q (b + u)) :=
    (bessel_affine_frame_completed_continuous z0 d hbc hs hq).comp (continuous_const.add continuous_id)
  have hh := (propagation_action_derivative hA v (t - b)).scomp t ((hasDerivAt_id t).sub_const b)
  simpa only [besselAffineFrameCoordinates, add_sub_cancel, one_smul,
    bessel_affine_frame_completed_eq z0 d b c q ht] using hh

theorem bessel_affine_frame_framed_curve_derivative (z0 d : ℂ) (q : ℝ → ℂ)
    {v : ℝ → BesselFramePerturbationState} {t : ℝ}
    (hz : -besselAffineFramePoint z0 d t ∈ Complex.slitPlane)
    (hv : HasDerivAt v (besselAffineFrameInteraction z0 d q t (v t)) t) :
    HasDerivAt (fun u => besselFramePerturbationFrame (besselAffineFramePoint z0 d u) (v u))
      (d * (besselFramePerturbationFrame (besselAffineFramePoint z0 d t) (v t)).2,
       d * (1 + 3 / (4 * besselAffineFramePoint z0 d t ^ 2) + q t) *
         (besselFramePerturbationFrame (besselAffineFramePoint z0 d t) (v t)).1) t := by
  have hP := bessel_affine_frame_path_column_derivative false z0 d t hz
  have hU := bessel_affine_frame_path_column_derivative true z0 d t hz
  have hdP := bessel_affine_frame_path_first_derivative false z0 d t hz
  have hdU := bessel_affine_frame_path_first_derivative true z0 d t hz
  have h0 := (hP.mul hv.fst).add (hU.mul hv.snd)
  have h1 := (hdP.mul hv.fst).add (hdU.mul hv.snd)
  have hW := bessel_frame_perturbation_actual_wronskian hz
  simp only [bessel_frame_perturbation_frame_apply]
  apply (h0.prodMk h1).congr_deriv
  simp only [bessel_affine_frame_interaction_apply, bessel_frame_perturbation_frame_apply, Prod.fst, Prod.snd]
  apply Prod.ext
  · dsimp only
    ring
  · dsimp only
    linear_combination -(d * q t *
      (besselFramePerturbationColumn false (besselAffineFramePoint z0 d t) * (v t).1 +
       besselFramePerturbationColumn true (besselAffineFramePoint z0 d t) * (v t).2) / 2) * hW

theorem bessel_affine_frame_actual_two_row_ode (z0 d : ℂ) {b c : ℝ} (hbc : b ≤ c)
    (hs : ∀ t ∈ Icc b c, BesselAffineFrameStrip (besselAffineFramePoint z0 d t))
    {q : ℝ → ℂ} (hq : ContinuousOn q (Icc b c)) (v : BesselFramePerturbationState)
    {t : ℝ} (ht : t ∈ Icc b c) :
    HasDerivAt (fun u => besselAffineFramePropagator z0 d b c q u v)
      (d * (besselAffineFramePropagator z0 d b c q t v).2,
       d * (1 + 3 / (4 * besselAffineFramePoint z0 d t ^ 2) + q t) *
         (besselAffineFramePropagator z0 d b c q t v).1) t :=
  bessel_affine_frame_framed_curve_derivative z0 d q (bessel_affine_frame_strip_reflected_slit (hs t ht))
    (bessel_affine_frame_coordinates_derivative z0 d hbc hs hq v ht)

theorem bessel_affine_frame_actual_relative_error (z0 d : ℂ) {b c : ℝ} (hbc : b ≤ c)
    (hs : ∀ t ∈ Icc b c, BesselAffineFrameStrip (besselAffineFramePoint z0 d t))
    {q : ℝ → ℂ} (hq : ContinuousOn q (Icc b c)) {t : ℝ} (ht : t ∈ Icc b c) :
    ‖besselAffineFrameCoordinates z0 d b c q t - ContinuousLinearMap.id ℂ BesselFramePerturbationState‖ ≤
      Real.exp (besselFramePerturbationMass
        (fun u => besselAffineFrameCompletedInteraction z0 d b c q (b + u)) (t - b)) - 1 :=
  bessel_frame_perturbation_propagator_error
    ((bessel_affine_frame_completed_continuous z0 d hbc hs hq).comp (continuous_const.add continuous_id))
    (sub_nonneg.mpr ht.1)

theorem bessel_affine_frame_actual_frame_error (z0 d : ℂ) {b c : ℝ} (hbc : b ≤ c)
    (hs : ∀ t ∈ Icc b c, BesselAffineFrameStrip (besselAffineFramePoint z0 d t))
    {q : ℝ → ℂ} (hq : ContinuousOn q (Icc b c)) {t : ℝ} (ht : t ∈ Icc b c) :
    ‖besselAffineFramePropagator z0 d b c q t - besselFramePerturbationFrame (besselAffineFramePoint z0 d t)‖ ≤
      2 * besselAffineFrameBound * (Real.exp (besselFramePerturbationMass
        (fun u => besselAffineFrameCompletedInteraction z0 d b c q (b + u)) (t - b)) - 1) := by
  have heq : besselAffineFramePropagator z0 d b c q t - besselFramePerturbationFrame (besselAffineFramePoint z0 d t) =
      (besselFramePerturbationFrame (besselAffineFramePoint z0 d t)).comp
        (besselAffineFrameCoordinates z0 d b c q t - ContinuousLinearMap.id ℂ BesselFramePerturbationState) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [besselAffineFramePropagator]
  rw [heq]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (bessel_affine_frame_operator_bounds (hs t ht)).1
      (bessel_affine_frame_actual_relative_error z0 d hbc hs hq ht) (norm_nonneg _)
      (mul_nonneg (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1).trans bessel_affine_frame_bound_spec.1)))

end RWZ
