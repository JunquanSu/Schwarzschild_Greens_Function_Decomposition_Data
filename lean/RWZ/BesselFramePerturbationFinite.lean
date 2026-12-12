import RWZ.BesselFramePerturbationCollar
import RWZ.BesselFramePerturbationLift

/-! Production facade: actual two-column finite-collar construction with
only continuous finite-window q data, both actual rows and length-independent
exp(C epsilon)-1 errors. Physical endpoint incidence is a separate consumer. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

noncomputable def besselFramePerturbationWindow (a b c : ℝ) (q : ℝ → ℂ) :
    ℝ → BesselFramePerturbationState →L[ℂ] BesselFramePerturbationState :=
  besselFramePerturbationPropagator a b (besselFramePerturbationWindowCoefficient b c q)

theorem bessel_frame_perturbation_window_initial (a b c : ℝ) (q : ℝ → ℂ) :
    besselFramePerturbationWindow a b c q b = besselFramePerturbationFrame (besselFramePerturbationPoint a b) :=
  bessel_frame_perturbation_propagator_initial _ _ _

theorem bessel_frame_perturbation_window_actual_ode {a b c : ℝ} (ha : 0 < a) (hbc : b ≤ c)
    {q : ℝ → ℂ} (hq : ContinuousOn q (Icc b c)) (v : BesselFramePerturbationState)
    {t : ℝ} (ht : t ∈ Icc b c) :
    HasDerivAt (fun u => besselFramePerturbationWindow a b c q u v)
      (Complex.I * (besselFramePerturbationWindow a b c q t v).2,
       Complex.I * (1 + 3 / (4 * besselFramePerturbationPoint a t ^ 2) + q t) *
         (besselFramePerturbationWindow a b c q t v).1) t := by
  have hh := bessel_frame_perturbation_actual_two_row_ode ha b
    (bessel_frame_perturbation_window_coefficient_continuous hbc hq) v t
  rw [bessel_frame_perturbation_window_coefficient_eq ht q] at hh
  exact hh

theorem bessel_frame_perturbation_window_error {a b c ε : ℝ} (ha : 0 < a) (hbc : b ≤ c)
    (hε : 0 ≤ ε) {q : ℝ → ℂ} (hq : ContinuousOn q (Icc b c))
    (hqb : ∀ u ∈ Icc b c, ‖q u‖ ≤ ε /
      (‖besselFramePerturbationPoint a u‖ * Real.sqrt ‖besselFramePerturbationPoint a u‖))
    {t : ℝ} (ht : t ∈ Icc b c) :
    ‖besselFramePerturbationWindow a b c q t - besselFramePerturbationFrame (besselFramePerturbationPoint a t)‖ ≤
      2 * besselFramePerturbationBound a * (Real.exp (besselFramePerturbationRate a ε) - 1) :=
  bessel_frame_perturbation_collar_frame_error ha hε
    (bessel_frame_perturbation_window_coefficient_continuous hbc hq) ht
    (fun u hu => by rw [bessel_frame_perturbation_window_coefficient_eq hu q]; exact hqb u hu)

theorem bessel_frame_perturbation_window_both_columns {a b c ε : ℝ} (ha : 0 < a) (hbc : b ≤ c)
    (hε : 0 ≤ ε) {q : ℝ → ℂ} (hq : ContinuousOn q (Icc b c))
    (hqb : ∀ u ∈ Icc b c, ‖q u‖ ≤ ε /
      (‖besselFramePerturbationPoint a u‖ * Real.sqrt ‖besselFramePerturbationPoint a u‖))
    {t : ℝ} (ht : t ∈ Icc b c) (first recessive : Bool) :
    ‖besselFramePerturbationStateRow first
      (besselFramePerturbationWindow a b c q t (besselFramePerturbationUnit recessive)) -
        besselFramePerturbationRow first recessive (besselFramePerturbationPoint a t)‖ ≤
      2 * besselFramePerturbationBound a * (Real.exp (besselFramePerturbationRate a ε) - 1) :=
  bessel_frame_perturbation_both_columns_rows ha hε
    (bessel_frame_perturbation_window_coefficient_continuous hbc hq) ht
    (fun u hu => by rw [bessel_frame_perturbation_window_coefficient_eq hu q]; exact hqb u hu) first recessive

theorem bessel_frame_perturbation_finite_exists {a b c ε : ℝ} (ha : 0 < a) (hbc : b ≤ c)
    (hε : 0 ≤ ε) {q : ℝ → ℂ} (hq : ContinuousOn q (Icc b c))
    (hqb : ∀ u ∈ Icc b c, ‖q u‖ ≤ ε /
      (‖besselFramePerturbationPoint a u‖ * Real.sqrt ‖besselFramePerturbationPoint a u‖)) :
    ∃ Y : ℝ → BesselFramePerturbationState →L[ℂ] BesselFramePerturbationState,
      Y b = besselFramePerturbationFrame (besselFramePerturbationPoint a b) ∧
      (∀ (v : BesselFramePerturbationState) t, t ∈ Icc b c →
        HasDerivAt (fun u => Y u v)
          (Complex.I * (Y t v).2,
           Complex.I * (1 + 3 / (4 * besselFramePerturbationPoint a t ^ 2) + q t) * (Y t v).1) t) ∧
      (∀ t, t ∈ Icc b c → ‖Y t - besselFramePerturbationFrame (besselFramePerturbationPoint a t)‖ ≤
        2 * besselFramePerturbationBound a * (Real.exp (besselFramePerturbationRate a ε) - 1)) :=
  ⟨besselFramePerturbationWindow a b c q, bessel_frame_perturbation_window_initial _ _ _ _,
    fun v _ ht => bessel_frame_perturbation_window_actual_ode ha hbc hq v ht,
    fun _ ht => bessel_frame_perturbation_window_error ha hbc hε hq hqb ht⟩

theorem bessel_frame_perturbation_exp_error_bound (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hh
  nlinarith only [hh]

theorem bessel_frame_perturbation_rate_frequency (a C R : ℝ) :
    besselFramePerturbationRate a (C / Real.sqrt R) = besselFramePerturbationRate a C / Real.sqrt R := by
  unfold besselFramePerturbationRate
  ring

end RWZ
