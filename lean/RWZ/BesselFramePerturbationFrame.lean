import RWZ.BesselFramePerturbationBounds

/-! Actual frame, explicit inverse from W=-2, and their uniform operator
norms along the entire lifted collar. State norm is max of its actual rows. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

abbrev BesselFramePerturbationState := ℂ × ℂ

noncomputable def besselFramePerturbationFrame (z : ℂ) :
    BesselFramePerturbationState →L[ℂ] BesselFramePerturbationState :=
  ((besselFramePerturbationColumn false z • ContinuousLinearMap.fst ℂ ℂ ℂ) +
    (besselFramePerturbationColumn true z • ContinuousLinearMap.snd ℂ ℂ ℂ)).prod
  ((besselFramePerturbationFirst false z • ContinuousLinearMap.fst ℂ ℂ ℂ) +
    (besselFramePerturbationFirst true z • ContinuousLinearMap.snd ℂ ℂ ℂ))

noncomputable def besselFramePerturbationInverse (z : ℂ) :
    BesselFramePerturbationState →L[ℂ] BesselFramePerturbationState :=
  (((-besselFramePerturbationFirst true z / 2) • ContinuousLinearMap.fst ℂ ℂ ℂ) +
    ((besselFramePerturbationColumn true z / 2) • ContinuousLinearMap.snd ℂ ℂ ℂ)).prod
  (((besselFramePerturbationFirst false z / 2) • ContinuousLinearMap.fst ℂ ℂ ℂ) -
    ((besselFramePerturbationColumn false z / 2) • ContinuousLinearMap.snd ℂ ℂ ℂ))

theorem bessel_frame_perturbation_frame_apply (z : ℂ) (v : BesselFramePerturbationState) :
    besselFramePerturbationFrame z v =
      (besselFramePerturbationColumn false z * v.1 + besselFramePerturbationColumn true z * v.2,
       besselFramePerturbationFirst false z * v.1 + besselFramePerturbationFirst true z * v.2) := by
  simp [besselFramePerturbationFrame]

theorem bessel_frame_perturbation_inverse_apply (z : ℂ) (v : BesselFramePerturbationState) :
    besselFramePerturbationInverse z v =
      ((besselFramePerturbationColumn true z * v.2 - besselFramePerturbationFirst true z * v.1) / 2,
       (besselFramePerturbationFirst false z * v.1 - besselFramePerturbationColumn false z * v.2) / 2) := by
  simp [besselFramePerturbationInverse]
  constructor <;> ring

theorem bessel_frame_perturbation_inverse_left {z : ℂ} (hz : -z ∈ Complex.slitPlane)
    (v : BesselFramePerturbationState) :
    besselFramePerturbationInverse z (besselFramePerturbationFrame z v) = v := by
  have hW := bessel_frame_perturbation_actual_wronskian hz
  rw [bessel_frame_perturbation_inverse_apply, bessel_frame_perturbation_frame_apply]
  apply Prod.ext
  · dsimp only
    linear_combination -(v.1 / 2) * hW
  · dsimp only
    linear_combination -(v.2 / 2) * hW

theorem bessel_frame_perturbation_inverse_right {z : ℂ} (hz : -z ∈ Complex.slitPlane)
    (v : BesselFramePerturbationState) :
    besselFramePerturbationFrame z (besselFramePerturbationInverse z v) = v := by
  have hW := bessel_frame_perturbation_actual_wronskian hz
  rw [bessel_frame_perturbation_frame_apply, bessel_frame_perturbation_inverse_apply]
  apply Prod.ext
  · dsimp only
    linear_combination -(v.1 / 2) * hW
  · dsimp only
    linear_combination -(v.2 / 2) * hW

theorem bessel_frame_perturbation_clm_prod_continuous
    {f g : ℝ → BesselFramePerturbationState →L[ℂ] ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun t => (f t).prod (g t)) := by
  have heq : (fun t => (f t).prod (g t)) = fun t =>
      (ContinuousLinearMap.inl ℂ ℂ ℂ).comp (f t) + (ContinuousLinearMap.inr ℂ ℂ ℂ).comp (g t) := by
    funext t
    apply ContinuousLinearMap.ext
    intro v
    simp
  rw [heq]
  exact (continuous_const.clm_comp hf).add (continuous_const.clm_comp hg)

theorem bessel_frame_perturbation_frame_continuous {a : ℝ} (ha : 0 < a) :
    Continuous (fun t => besselFramePerturbationFrame (besselFramePerturbationPoint a t)) := by
  have hP := bessel_frame_perturbation_row_continuous false false ha
  have hU := bessel_frame_perturbation_row_continuous false true ha
  have hdP := bessel_frame_perturbation_row_continuous true false ha
  have hdU := bessel_frame_perturbation_row_continuous true true ha
  change Continuous (fun t =>
    ((besselFramePerturbationRow false false (besselFramePerturbationPoint a t) • ContinuousLinearMap.fst ℂ ℂ ℂ) +
      (besselFramePerturbationRow false true (besselFramePerturbationPoint a t) • ContinuousLinearMap.snd ℂ ℂ ℂ)).prod
    ((besselFramePerturbationRow true false (besselFramePerturbationPoint a t) • ContinuousLinearMap.fst ℂ ℂ ℂ) +
      (besselFramePerturbationRow true true (besselFramePerturbationPoint a t) • ContinuousLinearMap.snd ℂ ℂ ℂ)))
  apply bessel_frame_perturbation_clm_prod_continuous <;> fun_prop

theorem bessel_frame_perturbation_inverse_continuous {a : ℝ} (ha : 0 < a) :
    Continuous (fun t => besselFramePerturbationInverse (besselFramePerturbationPoint a t)) := by
  have hP := bessel_frame_perturbation_row_continuous false false ha
  have hU := bessel_frame_perturbation_row_continuous false true ha
  have hdP := bessel_frame_perturbation_row_continuous true false ha
  have hdU := bessel_frame_perturbation_row_continuous true true ha
  unfold besselFramePerturbationRow at hP hU hdP hdU
  simp only [if_true, Bool.false_eq_true, if_false] at hP hU hdP hdU
  unfold besselFramePerturbationInverse
  apply bessel_frame_perturbation_clm_prod_continuous <;> fun_prop

theorem bessel_frame_perturbation_frame_bound {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖besselFramePerturbationFrame (besselFramePerturbationPoint a t)‖ ≤ 2 * besselFramePerturbationBound a := by
  have h := bessel_frame_perturbation_bound_spec ha
  have hB : 0 ≤ besselFramePerturbationBound a := (by norm_num : (0 : ℝ) ≤ 1).trans h.1
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) hB)
  intro v
  rw [bessel_frame_perturbation_frame_apply, Prod.norm_def]
  have hf := norm_fst_le v
  have hs := norm_snd_le v
  have hrow (first : Bool) :
      ‖besselFramePerturbationRow first false (besselFramePerturbationPoint a t) * v.1 +
        besselFramePerturbationRow first true (besselFramePerturbationPoint a t) * v.2‖ ≤
          2 * besselFramePerturbationBound a * ‖v‖ := by
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    have hp := mul_le_mul (h.2 first false t) hf (norm_nonneg _) hB
    have hu := mul_le_mul (h.2 first true t) hs (norm_nonneg _) hB
    nlinarith only [hp,hu]
  exact max_le (hrow false) (hrow true)

theorem bessel_frame_perturbation_inverse_bound {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖besselFramePerturbationInverse (besselFramePerturbationPoint a t)‖ ≤ besselFramePerturbationBound a := by
  have h := bessel_frame_perturbation_bound_spec ha
  have hB : 0 ≤ besselFramePerturbationBound a := (by norm_num : (0 : ℝ) ≤ 1).trans h.1
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro v
  rw [bessel_frame_perturbation_inverse_apply, Prod.norm_def]
  have hf := norm_fst_le v
  have hs := norm_snd_le v
  have hrow (b : Bool) :
      ‖(besselFramePerturbationRow true b (besselFramePerturbationPoint a t) * v.1 -
        besselFramePerturbationRow false b (besselFramePerturbationPoint a t) * v.2) / 2‖ ≤
          besselFramePerturbationBound a * ‖v‖ := by
    rw [norm_div]
    norm_num only [norm_ofNat]
    have hp := mul_le_mul (h.2 true b t) hf (norm_nonneg _) hB
    have hu := mul_le_mul (h.2 false b t) hs (norm_nonneg _) hB
    have hn := norm_sub_le (besselFramePerturbationRow true b (besselFramePerturbationPoint a t) * v.1)
      (besselFramePerturbationRow false b (besselFramePerturbationPoint a t) * v.2)
    rw [norm_mul, norm_mul] at hn
    linarith only [hp,hu,hn]
  apply max_le
  · have hh := hrow true
    simp only [besselFramePerturbationRow, Bool.false_eq_true, if_false, if_true] at hh
    have heq : (besselFramePerturbationColumn true (besselFramePerturbationPoint a t) * v.2 -
        besselFramePerturbationFirst true (besselFramePerturbationPoint a t) * v.1) / 2 =
      -((besselFramePerturbationFirst true (besselFramePerturbationPoint a t) * v.1 -
        besselFramePerturbationColumn true (besselFramePerturbationPoint a t) * v.2) / 2) := by ring
    simpa only [heq, norm_neg] using hh
  · exact hrow false

end RWZ
