import RWZ.BesselAffineFramePerturbationFlow

/-! Derived affine L1 error from actual clearance and Jacobian. The closed
disk consumer proves those geometric facts. No desired kernel bound enters. -/
namespace RWZ
open Complex Filter Set MeasureTheory intervalIntegral
open scoped Topology

noncomputable def besselAffineFrameRate (ε : ℝ) : ℝ := 128 * besselAffineFrameBound ^ 2 * ε

theorem bessel_affine_frame_profile_bound {ε t : ℝ} {z : ℂ} (hε : 0 ≤ ε)
    (hc : ‖besselFramePerturbationPoint 1 t‖ / 2 ≤ ‖z‖) :
    ε / (‖z‖ * Real.sqrt ‖z‖) ≤
      (4 * ε) / (‖besselFramePerturbationPoint 1 t‖ * Real.sqrt ‖besselFramePerturbationPoint 1 t‖) := by
  have hn0 : 0 < ‖besselFramePerturbationPoint 1 t‖ :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (bessel_frame_perturbation_point_norm (by norm_num) t).1
  have hn : 0 < ‖z‖ := lt_of_lt_of_le (by positivity : 0 < ‖besselFramePerturbationPoint 1 t‖ / 2) hc
  have hs : Real.sqrt ‖besselFramePerturbationPoint 1 t‖ / 2 ≤ Real.sqrt ‖z‖ := by
    apply (Real.le_sqrt (by positivity) hn.le).2
    rw [div_pow, Real.sq_sqrt hn0.le]
    norm_num
    linarith only [hc,hn0]
  have hp := mul_le_mul hc hs (by positivity : 0 ≤ Real.sqrt ‖besselFramePerturbationPoint 1 t‖ / 2) hn.le
  have hd : ‖besselFramePerturbationPoint 1 t‖ * Real.sqrt ‖besselFramePerturbationPoint 1 t‖ ≤
      4 * (‖z‖ * Real.sqrt ‖z‖) := by nlinarith only [hp]
  apply (div_le_div_iff₀ (mul_pos hn (Real.sqrt_pos.2 hn)) (mul_pos hn0 (Real.sqrt_pos.2 hn0))).2
  have hh := mul_le_mul_of_nonneg_left hd hε
  nlinarith only [hh]

theorem bessel_affine_frame_actual_mass_bound (z0 d : ℂ) {b c ε : ℝ} (hbc : b ≤ c)
    (hε : 0 ≤ ε) (hd : ‖d‖ ≤ 2)
    (hs : ∀ t ∈ Icc b c, BesselAffineFrameStrip (besselAffineFramePoint z0 d t))
    (hn : ∀ t ∈ Icc b c, ‖besselFramePerturbationPoint 1 t‖ / 2 ≤ ‖besselAffineFramePoint z0 d t‖)
    {q : ℝ → ℂ} (hq : ContinuousOn q (Icc b c))
    (hqb : ∀ t ∈ Icc b c, ‖q t‖ ≤ ε /
      (‖besselAffineFramePoint z0 d t‖ * Real.sqrt ‖besselAffineFramePoint z0 d t‖))
    {t : ℝ} (ht : t ∈ Icc b c) :
    besselFramePerturbationMass (fun u => besselAffineFrameCompletedInteraction z0 d b c q (b + u)) (t - b) ≤
      besselAffineFrameRate ε := by
  let qg := besselFramePerturbationWindowCoefficient b c q
  have hqg : Continuous qg := bessel_frame_perturbation_window_coefficient_continuous hbc hq
  have hsource := bessel_frame_perturbation_source_l1 (by norm_num : (0 : ℝ) < 1)
    (show 0 ≤ 4 * ε by positivity) hqg ht.1
    (fun u hu => by
      have hu' : u ∈ Icc b c := ⟨hu.1,hu.2.trans ht.2⟩
      change ‖besselFramePerturbationWindowCoefficient b c q u‖ ≤ _
      rw [bessel_frame_perturbation_window_coefficient_eq hu' q]
      exact (hqb u hu').trans (bessel_affine_frame_profile_bound hε (hn u hu')))
  norm_num [besselFramePerturbationWeightFactor] at hsource
  have hi := bessel_affine_frame_completed_continuous z0 d hbc hs hq
  unfold besselFramePerturbationMass
  change (∫ u in (0 : ℝ)..t - b, (fun x => ‖besselAffineFrameCompletedInteraction z0 d b c q x‖) (b + u)) ≤ _
  rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => ‖besselAffineFrameCompletedInteraction z0 d b c q x‖) b,
    add_zero,add_sub_cancel]
  calc
    _ ≤ ∫ u in b..t, (4 * besselAffineFrameBound ^ 2) * ‖qg u‖ := by
      apply intervalIntegral.integral_mono_on ht.1 (hi.norm.intervalIntegrable b t)
        ((continuous_const.mul hqg.norm).intervalIntegrable b t)
      intro u hu
      have hu' : u ∈ Icc b c := ⟨hu.1,hu.2.trans ht.2⟩
      rw [bessel_affine_frame_completed_eq z0 d b c q hu']
      change ‖besselAffineFrameInteraction z0 d q u‖ ≤
        (4 * besselAffineFrameBound ^ 2) * ‖besselFramePerturbationWindowCoefficient b c q u‖
      rw [bessel_frame_perturbation_window_coefficient_eq hu' q]
      have hh := bessel_affine_frame_interaction_bound z0 d q u (hs u hu')
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2 * besselAffineFrameBound ^ 2)) (norm_nonneg (q u))
      exact hh.trans (by nlinarith only [hm])
    _ = (4 * besselAffineFrameBound ^ 2) * (∫ u in b..t, ‖qg u‖) := intervalIntegral.integral_const_mul _ _
    _ ≤ (4 * besselAffineFrameBound ^ 2) * (8 * (4 * ε)) :=
      mul_le_mul_of_nonneg_left hsource (by positivity)
    _ = _ := by unfold besselAffineFrameRate; ring

theorem bessel_affine_frame_uniform_relative_error (z0 d : ℂ) {b c ε : ℝ} (hbc : b ≤ c)
    (hε : 0 ≤ ε) (hd : ‖d‖ ≤ 2)
    (hs : ∀ t ∈ Icc b c, BesselAffineFrameStrip (besselAffineFramePoint z0 d t))
    (hn : ∀ t ∈ Icc b c, ‖besselFramePerturbationPoint 1 t‖ / 2 ≤ ‖besselAffineFramePoint z0 d t‖)
    {q : ℝ → ℂ} (hq : ContinuousOn q (Icc b c))
    (hqb : ∀ t ∈ Icc b c, ‖q t‖ ≤ ε /
      (‖besselAffineFramePoint z0 d t‖ * Real.sqrt ‖besselAffineFramePoint z0 d t‖))
    {t : ℝ} (ht : t ∈ Icc b c) :
    ‖besselAffineFrameCoordinates z0 d b c q t - ContinuousLinearMap.id ℂ BesselFramePerturbationState‖ ≤
      Real.exp (besselAffineFrameRate ε) - 1 :=
  (bessel_affine_frame_actual_relative_error z0 d hbc hs hq ht).trans
    (sub_le_sub_right (Real.exp_le_exp.mpr
      (bessel_affine_frame_actual_mass_bound z0 d hbc hε hd hs hn hq hqb ht)) 1)

theorem bessel_affine_frame_uniform_error (z0 d : ℂ) {b c ε : ℝ} (hbc : b ≤ c)
    (hε : 0 ≤ ε) (hd : ‖d‖ ≤ 2)
    (hs : ∀ t ∈ Icc b c, BesselAffineFrameStrip (besselAffineFramePoint z0 d t))
    (hn : ∀ t ∈ Icc b c, ‖besselFramePerturbationPoint 1 t‖ / 2 ≤ ‖besselAffineFramePoint z0 d t‖)
    {q : ℝ → ℂ} (hq : ContinuousOn q (Icc b c))
    (hqb : ∀ t ∈ Icc b c, ‖q t‖ ≤ ε /
      (‖besselAffineFramePoint z0 d t‖ * Real.sqrt ‖besselAffineFramePoint z0 d t‖))
    {t : ℝ} (ht : t ∈ Icc b c) :
    ‖besselAffineFramePropagator z0 d b c q t - besselFramePerturbationFrame (besselAffineFramePoint z0 d t)‖ ≤
      2 * besselAffineFrameBound * (Real.exp (besselAffineFrameRate ε) - 1) := by
  apply (bessel_affine_frame_actual_frame_error z0 d hbc hs hq ht).trans
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (Real.exp_le_exp.mpr
      (bessel_affine_frame_actual_mass_bound z0 d hbc hε hd hs hn hq hqb ht)) 1)
    (mul_nonneg (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1).trans bessel_affine_frame_bound_spec.1))

end RWZ
