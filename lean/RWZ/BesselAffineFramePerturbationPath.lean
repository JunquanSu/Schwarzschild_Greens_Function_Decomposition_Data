import RWZ.BesselAffineFramePerturbationStrip

/-! Actual affine derivative and Jacobian-conjugated interaction.
Only geometric strip membership is required; the disk consumer proves it. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

theorem bessel_affine_frame_path_column_derivative (b : Bool) (z0 d : ℂ) (t : ℝ)
    (hz : -besselAffineFramePoint z0 d t ∈ Complex.slitPlane) :
    HasDerivAt (fun u => besselFramePerturbationColumn b (besselAffineFramePoint z0 d u))
      (besselFramePerturbationFirst b (besselAffineFramePoint z0 d t) * d) t := by
  have hd := ((hasDerivAt_id (t : ℂ)).const_mul d).const_add z0
  simpa only [besselAffineFramePoint, Function.comp_apply, mul_one] using
    ((bessel_frame_perturbation_column_hasDerivAt b hz).comp (t : ℂ) hd).comp_ofReal

theorem bessel_affine_frame_path_first_derivative (b : Bool) (z0 d : ℂ) (t : ℝ)
    (hz : -besselAffineFramePoint z0 d t ∈ Complex.slitPlane) :
    HasDerivAt (fun u => besselFramePerturbationFirst b (besselAffineFramePoint z0 d u))
      (((1 + 3 / (4 * besselAffineFramePoint z0 d t ^ 2)) *
        besselFramePerturbationColumn b (besselAffineFramePoint z0 d t)) * d) t := by
  have hd := ((hasDerivAt_id (t : ℂ)).const_mul d).const_add z0
  simpa only [besselAffineFramePoint, Function.comp_apply, mul_one] using
    ((bessel_frame_perturbation_first_hasDerivAt b hz).comp (t : ℂ) hd).comp_ofReal

theorem bessel_affine_frame_path_row_continuousOn (first b : Bool) (z0 d : ℂ) {S : Set ℝ}
    (hs : ∀ t ∈ S, -besselAffineFramePoint z0 d t ∈ Complex.slitPlane) :
    ContinuousOn (fun t => besselFramePerturbationRow first b (besselAffineFramePoint z0 d t)) S := by
  intro t ht
  cases first
  · exact (bessel_affine_frame_path_column_derivative b z0 d t (hs t ht)).continuousAt.continuousWithinAt
  · exact (bessel_affine_frame_path_first_derivative b z0 d t (hs t ht)).continuousAt.continuousWithinAt

theorem bessel_affine_frame_clm_prod_continuousOn {S : Set ℝ}
    {f g : ℝ → BesselFramePerturbationState →L[ℂ] ℂ} (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun t => (f t).prod (g t)) S := by
  have heq : (fun t => (f t).prod (g t)) = fun t =>
      (ContinuousLinearMap.inl ℂ ℂ ℂ).comp (f t) + (ContinuousLinearMap.inr ℂ ℂ ℂ).comp (g t) := by
    funext t
    apply ContinuousLinearMap.ext
    intro v
    simp
  rw [heq]
  exact (continuousOn_const.clm_comp hf).add (continuousOn_const.clm_comp hg)

theorem bessel_affine_frame_path_operators_continuousOn (z0 d : ℂ) {S : Set ℝ}
    (hs : ∀ t ∈ S, -besselAffineFramePoint z0 d t ∈ Complex.slitPlane) :
    ContinuousOn (fun t => besselFramePerturbationFrame (besselAffineFramePoint z0 d t)) S ∧
      ContinuousOn (fun t => besselFramePerturbationInverse (besselAffineFramePoint z0 d t)) S := by
  have hP := bessel_affine_frame_path_row_continuousOn false false z0 d hs
  have hU := bessel_affine_frame_path_row_continuousOn false true z0 d hs
  have hdP := bessel_affine_frame_path_row_continuousOn true false z0 d hs
  have hdU := bessel_affine_frame_path_row_continuousOn true true z0 d hs
  unfold besselFramePerturbationRow at hP hU hdP hdU
  simp only [if_true, Bool.false_eq_true, if_false] at hP hU hdP hdU
  constructor
  · unfold besselFramePerturbationFrame
    apply bessel_affine_frame_clm_prod_continuousOn <;> fun_prop
  · unfold besselFramePerturbationInverse
    apply bessel_affine_frame_clm_prod_continuousOn <;> fun_prop

noncomputable def besselAffineFrameInteraction (z0 d : ℂ) (q : ℝ → ℂ) (t : ℝ) :
    BesselFramePerturbationState →L[ℂ] BesselFramePerturbationState :=
  (besselFramePerturbationInverse (besselAffineFramePoint z0 d t)).comp
    (((d * q t) • besselFramePerturbationKick).comp
      (besselFramePerturbationFrame (besselAffineFramePoint z0 d t)))

theorem bessel_affine_frame_interaction_apply (z0 d : ℂ) (q : ℝ → ℂ) (t : ℝ)
    (v : BesselFramePerturbationState) :
    besselAffineFrameInteraction z0 d q t v =
      (besselFramePerturbationColumn true (besselAffineFramePoint z0 d t) *
        (d * q t * (besselFramePerturbationFrame (besselAffineFramePoint z0 d t) v).1) / 2,
       -besselFramePerturbationColumn false (besselAffineFramePoint z0 d t) *
        (d * q t * (besselFramePerturbationFrame (besselAffineFramePoint z0 d t) v).1) / 2) := by
  simp only [besselAffineFrameInteraction, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    bessel_frame_perturbation_kick_apply, Prod.smul_mk, smul_zero, smul_eq_mul]
  rw [bessel_frame_perturbation_inverse_apply]
  simp only [mul_zero, sub_zero, zero_sub]
  apply Prod.ext <;> ring

theorem bessel_affine_frame_interaction_continuousOn (z0 d : ℂ) {S : Set ℝ}
    (hs : ∀ t ∈ S, -besselAffineFramePoint z0 d t ∈ Complex.slitPlane)
    {q : ℝ → ℂ} (hq : ContinuousOn q S) : ContinuousOn (besselAffineFrameInteraction z0 d q) S := by
  have hh := bessel_affine_frame_path_operators_continuousOn z0 d hs
  unfold besselAffineFrameInteraction
  exact hh.2.clm_comp (((continuousOn_const.mul hq).smul continuousOn_const).clm_comp hh.1)

theorem bessel_affine_frame_interaction_bound (z0 d : ℂ) (q : ℝ → ℂ) (t : ℝ)
    (hz : BesselAffineFrameStrip (besselAffineFramePoint z0 d t)) :
    ‖besselAffineFrameInteraction z0 d q t‖ ≤ 2 * besselAffineFrameBound ^ 2 * ‖d‖ * ‖q t‖ := by
  have hB : 0 ≤ besselAffineFrameBound := (by norm_num : (0 : ℝ) ≤ 1).trans bessel_affine_frame_bound_spec.1
  have hF := bessel_affine_frame_operator_bounds hz
  have hK : ‖(d * q t) • besselFramePerturbationKick‖ ≤ ‖d‖ * ‖q t‖ := by
    have he : ‖(d * q t) • besselFramePerturbationKick‖ = ‖d * q t‖ * ‖besselFramePerturbationKick‖ :=
      _root_.norm_smul (d * q t) besselFramePerturbationKick
    rw [he, norm_mul]
    exact (mul_le_mul_of_nonneg_left bessel_frame_perturbation_kick_bound (by positivity)).trans_eq (mul_one _)
  unfold besselAffineFrameInteraction
  calc
    _ ≤ ‖besselFramePerturbationInverse (besselAffineFramePoint z0 d t)‖ *
        ‖((d * q t) • besselFramePerturbationKick).comp (besselFramePerturbationFrame (besselAffineFramePoint z0 d t))‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ besselAffineFrameBound * ((‖d‖ * ‖q t‖) * (2 * besselAffineFrameBound)) :=
      mul_le_mul hF.2 ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hK hF.1 (norm_nonneg _) (by positivity))) (norm_nonneg _) hB
    _ = _ := by ring

end RWZ
