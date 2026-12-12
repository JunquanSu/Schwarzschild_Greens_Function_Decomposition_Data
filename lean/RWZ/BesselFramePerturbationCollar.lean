import RWZ.BesselFramePerturbationPropagator
import RWZ.BesselFramePerturbationWeight
import Mathlib.Topology.Order.ProjIcc

/-! Full finite-collar interaction/error theorem, with actual |z|^-3/2
input and a length-independent proved constant. Both actual columns occur. -/
namespace RWZ
open Complex Filter Set MeasureTheory intervalIntegral
open scoped Topology

noncomputable def besselFramePerturbationRate (a ε : ℝ) : ℝ :=
  16 * besselFramePerturbationBound a ^ 2 * besselFramePerturbationWeightFactor a * ε

theorem bessel_frame_perturbation_collar_mass {a b c t ε : ℝ} (ha : 0 < a) (hε : 0 ≤ ε)
    {q : ℝ → ℂ} (hq : Continuous q) (ht : t ∈ Icc b c)
    (hqb : ∀ u ∈ Icc b c, ‖q u‖ ≤ ε /
      (‖besselFramePerturbationPoint a u‖ * Real.sqrt ‖besselFramePerturbationPoint a u‖)) :
    besselFramePerturbationMass (fun u => besselFramePerturbationInteraction a q (b + u)) (t - b) ≤
      besselFramePerturbationRate a ε := by
  have hi := bessel_frame_perturbation_interaction_continuous ha hq
  have hb := bessel_frame_perturbation_source_l1 ha hε hq ht.1
    (fun u hu => hqb u ⟨hu.1, hu.2.trans ht.2⟩)
  unfold besselFramePerturbationMass
  change (∫ u in (0 : ℝ)..t - b, (fun x => ‖besselFramePerturbationInteraction a q x‖) (b + u)) ≤ _
  rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => ‖besselFramePerturbationInteraction a q x‖) b,
    add_zero, add_sub_cancel]
  calc
    _ ≤ ∫ u in b..t, (2 * besselFramePerturbationBound a ^ 2) * ‖q u‖ := by
      apply intervalIntegral.integral_mono_on ht.1 (hi.norm.intervalIntegrable b t)
        ((continuous_const.mul hq.norm).intervalIntegrable b t)
      intro u _
      exact bessel_frame_perturbation_interaction_bound ha q u
    _ = (2 * besselFramePerturbationBound a ^ 2) * (∫ u in b..t, ‖q u‖) :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ (2 * besselFramePerturbationBound a ^ 2) * (8 * besselFramePerturbationWeightFactor a * ε) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by unfold besselFramePerturbationRate; ring

theorem bessel_frame_perturbation_collar_relative_error {a b c t ε : ℝ} (ha : 0 < a) (hε : 0 ≤ ε)
    {q : ℝ → ℂ} (hq : Continuous q) (ht : t ∈ Icc b c)
    (hqb : ∀ u ∈ Icc b c, ‖q u‖ ≤ ε /
      (‖besselFramePerturbationPoint a u‖ * Real.sqrt ‖besselFramePerturbationPoint a u‖)) :
    ‖besselFramePerturbationCoordinates a b q t - ContinuousLinearMap.id ℂ BesselFramePerturbationState‖ ≤
      Real.exp (besselFramePerturbationRate a ε) - 1 :=
  (bessel_frame_perturbation_actual_relative_error ha hq ht.1).trans
    (sub_le_sub_right (Real.exp_le_exp.mpr (bessel_frame_perturbation_collar_mass ha hε hq ht hqb)) 1)

theorem bessel_frame_perturbation_collar_frame_error {a b c t ε : ℝ} (ha : 0 < a) (hε : 0 ≤ ε)
    {q : ℝ → ℂ} (hq : Continuous q) (ht : t ∈ Icc b c)
    (hqb : ∀ u ∈ Icc b c, ‖q u‖ ≤ ε /
      (‖besselFramePerturbationPoint a u‖ * Real.sqrt ‖besselFramePerturbationPoint a u‖)) :
    ‖besselFramePerturbationPropagator a b q t - besselFramePerturbationFrame (besselFramePerturbationPoint a t)‖ ≤
      2 * besselFramePerturbationBound a * (Real.exp (besselFramePerturbationRate a ε) - 1) := by
  apply (bessel_frame_perturbation_actual_frame_error ha hq ht.1).trans
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (Real.exp_le_exp.mpr (bessel_frame_perturbation_collar_mass ha hε hq ht hqb)) 1)
    (mul_nonneg (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1).trans (bessel_frame_perturbation_bound_spec ha).1))

noncomputable def besselFramePerturbationUnit (recessive : Bool) : BesselFramePerturbationState :=
  if recessive then (0, 1) else (1, 0)

noncomputable def besselFramePerturbationStateRow (first : Bool) (v : BesselFramePerturbationState) : ℂ :=
  if first then v.2 else v.1

theorem bessel_frame_perturbation_both_columns_rows {a b c t ε : ℝ} (ha : 0 < a) (hε : 0 ≤ ε)
    {q : ℝ → ℂ} (hq : Continuous q) (ht : t ∈ Icc b c)
    (hqb : ∀ u ∈ Icc b c, ‖q u‖ ≤ ε /
      (‖besselFramePerturbationPoint a u‖ * Real.sqrt ‖besselFramePerturbationPoint a u‖))
    (first recessive : Bool) :
    ‖besselFramePerturbationStateRow first
      (besselFramePerturbationPropagator a b q t (besselFramePerturbationUnit recessive)) -
        besselFramePerturbationRow first recessive (besselFramePerturbationPoint a t)‖ ≤
      2 * besselFramePerturbationBound a * (Real.exp (besselFramePerturbationRate a ε) - 1) := by
  have hb := bessel_frame_perturbation_collar_frame_error ha hε hq ht hqb
  have hunit : ‖besselFramePerturbationUnit recessive‖ = 1 := by
    cases recessive <;> norm_num [besselFramePerturbationUnit, Prod.norm_def]
  have hvec := ((besselFramePerturbationPropagator a b q t -
    besselFramePerturbationFrame (besselFramePerturbationPoint a t)).le_opNorm (besselFramePerturbationUnit recessive)).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  rw [hunit, mul_one] at hvec
  have hrow : ‖besselFramePerturbationStateRow first
      ((besselFramePerturbationPropagator a b q t - besselFramePerturbationFrame (besselFramePerturbationPoint a t))
        (besselFramePerturbationUnit recessive))‖ ≤
    ‖(besselFramePerturbationPropagator a b q t - besselFramePerturbationFrame (besselFramePerturbationPoint a t))
        (besselFramePerturbationUnit recessive)‖ := by
    cases first
    · exact norm_fst_le _
    · exact norm_snd_le _
  have hh := hrow.trans hvec
  cases first <;> cases recessive <;>
    simpa [besselFramePerturbationStateRow, besselFramePerturbationUnit,
      bessel_frame_perturbation_frame_apply, besselFramePerturbationRow] using hh

noncomputable def besselFramePerturbationWindowCoefficient (b c : ℝ) (q : ℝ → ℂ) (t : ℝ) : ℂ :=
  q (max b (min c t))

theorem bessel_frame_perturbation_window_coefficient_continuous {b c : ℝ} (hbc : b ≤ c)
    {q : ℝ → ℂ} (hq : ContinuousOn q (Icc b c)) :
    Continuous (besselFramePerturbationWindowCoefficient b c q) :=
  hq.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    (fun _ => ⟨le_max_left _ _, max_le hbc (min_le_left _ _)⟩)

theorem bessel_frame_perturbation_window_coefficient_eq {b c t : ℝ} (ht : t ∈ Icc b c)
    (q : ℝ → ℂ) : besselFramePerturbationWindowCoefficient b c q t = q t := by
  simp only [besselFramePerturbationWindowCoefficient, min_eq_right ht.2, max_eq_right ht.1]

end RWZ
