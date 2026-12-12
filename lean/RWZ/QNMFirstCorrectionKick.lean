import RWZ.QNMFirstCorrectionProducts

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def liftedKick (z : ℂ) : BesselFramePerturbationState →L[ℂ] BesselFramePerturbationState :=
  (besselFramePerturbationInverse z).comp
    (besselFramePerturbationKick.comp (besselFramePerturbationFrame z))

theorem lifted_kick_apply (z : ℂ) (v : BesselFramePerturbationState) :
    liftedKick z v=
      ((columnProduct true false z*v.1+columnProduct true true z*v.2)/2,
       -(columnProduct false false z*v.1+columnProduct false true z*v.2)/2) := by
  simp only [liftedKick,ContinuousLinearMap.comp_apply,bessel_frame_perturbation_kick_apply,
    bessel_frame_perturbation_inverse_apply,bessel_frame_perturbation_frame_apply]
  apply Prod.ext <;> dsimp only [columnProduct] <;> ring

theorem interaction_factor (z0 d : ℂ) (q : ℝ→ℂ) (t : ℝ) :
    besselAffineFrameInteraction z0 d q t=(d*q t) • liftedKick (besselAffineFramePoint z0 d t) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [besselAffineFrameInteraction,liftedKick,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply,map_smul]

theorem lifted_kick_bound {z : ℂ} (hz : BesselAffineFrameStrip z) :
    ‖liftedKick z‖≤2*besselAffineFrameBound^2 := by
  have hh := bessel_affine_frame_interaction_bound z 1 (fun _=>1) 0 (by simpa [besselAffineFramePoint] using hz)
  rw [interaction_factor] at hh
  simpa [besselAffineFramePoint] using hh

theorem lifted_kick_lipschitz (t : ℝ) {z : ℂ}
    (hz : ‖z-besselFramePerturbationPoint 1 t‖≤1/4) :
    ‖liftedKick z-liftedKick (besselFramePerturbationPoint 1 t)‖≤
      (2*besselAffineFrameBound^2)*‖z-besselFramePerturbationPoint 1 t‖ := by
  let z0 := besselFramePerturbationPoint 1 t
  let K := (2*besselAffineFrameBound^2)*‖z-z0‖
  have hK : 0≤K := by dsimp [K];positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro v
  have hrow (b : Bool) :
      ‖((columnProduct b false z-columnProduct b false z0)*v.1+
        (columnProduct b true z-columnProduct b true z0)*v.2)/2‖≤K*‖v‖ := by
    have h1 : ‖columnProduct b false z-columnProduct b false z0‖≤K := column_product_lipschitz b false t hz
    have h2 : ‖columnProduct b true z-columnProduct b true z0‖≤K := column_product_lipschitz b true t hz
    have hm1 := mul_le_mul h1 (norm_fst_le v) (norm_nonneg _) hK
    have hm2 := mul_le_mul h2 (norm_snd_le v) (norm_nonneg _) hK
    have ha := norm_add_le ((columnProduct b false z-columnProduct b false z0)*v.1)
      ((columnProduct b true z-columnProduct b true z0)*v.2)
    rw [norm_div]
    norm_num only [Complex.norm_ofNat]
    rw [norm_mul,norm_mul] at ha
    nlinarith only [hm1,hm2,ha]
  rw [ContinuousLinearMap.sub_apply,lifted_kick_apply,lifted_kick_apply]
  have he :
      ((columnProduct true false z*v.1+columnProduct true true z*v.2)/2,
       -(columnProduct false false z*v.1+columnProduct false true z*v.2)/2)-
      ((columnProduct true false z0*v.1+columnProduct true true z0*v.2)/2,
       -(columnProduct false false z0*v.1+columnProduct false true z0*v.2)/2)=
      (((columnProduct true false z-columnProduct true false z0)*v.1+
        (columnProduct true true z-columnProduct true true z0)*v.2)/2,
       -(((columnProduct false false z-columnProduct false false z0)*v.1+
        (columnProduct false true z-columnProduct false true z0)*v.2)/2)) := by
    apply Prod.ext <;> simp only [Prod.mk_sub_mk,Prod.fst,Prod.snd] <;> ring
  rw [he,Prod.norm_def,norm_neg]
  exact max_le (hrow true) (hrow false)

end RWZ.QNMFirstCorrection
