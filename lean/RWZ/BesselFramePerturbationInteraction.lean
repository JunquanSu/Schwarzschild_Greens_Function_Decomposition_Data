import RWZ.BesselFramePerturbationFrame

/-! The ACTUAL frame-conjugated perturbation, not a postulated interaction.
Both value and derivative rows are present in the exact frame/inverse. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

noncomputable def besselFramePerturbationKick :
    BesselFramePerturbationState →L[ℂ] BesselFramePerturbationState :=
  (0 : BesselFramePerturbationState →L[ℂ] ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)

theorem bessel_frame_perturbation_kick_apply (v : BesselFramePerturbationState) :
    besselFramePerturbationKick v = (0, v.1) := by
  simp [besselFramePerturbationKick]

theorem bessel_frame_perturbation_kick_bound : ‖besselFramePerturbationKick‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  rw [bessel_frame_perturbation_kick_apply, Prod.norm_def, norm_zero, one_mul]
  exact max_le (norm_nonneg _) (norm_fst_le v)

noncomputable def besselFramePerturbationInteraction (a : ℝ) (q : ℝ → ℂ) (t : ℝ) :
    BesselFramePerturbationState →L[ℂ] BesselFramePerturbationState :=
  (besselFramePerturbationInverse (besselFramePerturbationPoint a t)).comp
    (((Complex.I * q t) • besselFramePerturbationKick).comp
      (besselFramePerturbationFrame (besselFramePerturbationPoint a t)))

theorem bessel_frame_perturbation_interaction_apply (a : ℝ) (q : ℝ → ℂ)
    (t : ℝ) (v : BesselFramePerturbationState) :
    besselFramePerturbationInteraction a q t v =
      (besselFramePerturbationColumn true (besselFramePerturbationPoint a t) *
        (Complex.I * q t * (besselFramePerturbationFrame (besselFramePerturbationPoint a t) v).1) / 2,
       -besselFramePerturbationColumn false (besselFramePerturbationPoint a t) *
        (Complex.I * q t * (besselFramePerturbationFrame (besselFramePerturbationPoint a t) v).1) / 2) := by
  simp only [besselFramePerturbationInteraction, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, bessel_frame_perturbation_kick_apply,
    Prod.smul_mk, smul_zero, smul_eq_mul]
  rw [bessel_frame_perturbation_inverse_apply]
  simp only [mul_zero, sub_zero, zero_sub]
  apply Prod.ext <;> ring

theorem bessel_frame_perturbation_interaction_continuous {a : ℝ} (ha : 0 < a)
    {q : ℝ → ℂ} (hq : Continuous q) : Continuous (besselFramePerturbationInteraction a q) := by
  unfold besselFramePerturbationInteraction
  exact (bessel_frame_perturbation_inverse_continuous ha).clm_comp
    (((continuous_const.mul hq).smul continuous_const).clm_comp
      (bessel_frame_perturbation_frame_continuous ha))

theorem bessel_frame_perturbation_interaction_bound {a : ℝ} (ha : 0 < a)
    (q : ℝ → ℂ) (t : ℝ) :
    ‖besselFramePerturbationInteraction a q t‖ ≤
      2 * besselFramePerturbationBound a ^ 2 * ‖q t‖ := by
  have hB : 0 ≤ besselFramePerturbationBound a := (by norm_num : (0 : ℝ) ≤ 1).trans
    (bessel_frame_perturbation_bound_spec ha).1
  have hK : ‖(Complex.I * q t) • besselFramePerturbationKick‖ ≤ ‖q t‖ := by
    have he : ‖(Complex.I * q t) • besselFramePerturbationKick‖ =
        ‖Complex.I * q t‖ * ‖besselFramePerturbationKick‖ :=
      _root_.norm_smul (Complex.I * q t) besselFramePerturbationKick
    rw [he, norm_mul, norm_I, one_mul]
    exact (mul_le_mul_of_nonneg_left bessel_frame_perturbation_kick_bound (norm_nonneg _)).trans_eq (mul_one _)
  unfold besselFramePerturbationInteraction
  calc
    _ ≤ ‖besselFramePerturbationInverse (besselFramePerturbationPoint a t)‖ *
        ‖((Complex.I * q t) • besselFramePerturbationKick).comp
          (besselFramePerturbationFrame (besselFramePerturbationPoint a t))‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ besselFramePerturbationBound a * (‖q t‖ * (2 * besselFramePerturbationBound a)) :=
      mul_le_mul (bessel_frame_perturbation_inverse_bound ha t)
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hK (bessel_frame_perturbation_frame_bound ha t) (norm_nonneg _) (norm_nonneg _)))
        (norm_nonneg _) hB
    _ = _ := by ring

end RWZ
