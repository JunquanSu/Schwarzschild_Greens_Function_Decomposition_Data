import RWZ.QNMFirstCorrectionGeometry
import RWZ.HorizonCriticalTransferBounds

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def longEndpoint (start : Bool) (δ R : ℝ) : ℝ := if start then -δ*R else δ*R

theorem long_endpoint_mem (start : Bool) {δ R : ℝ} (hδR : 0≤δ*R) :
    longEndpoint start δ R∈window δ R := by
  cases start <;> simp only [longEndpoint,Bool.false_eq_true,if_false,if_true,window,mem_Icc]
  all_goals constructor <;> nlinarith only [hδR]

theorem long_endpoint_height (start : Bool) {a R δ : ℝ} {s : ℂ}
    (ha : 0≤a) (hR : besselAffineFrameDiskCutoff a≤R) (hs : ‖s+(R:ℂ)‖≤a)
    (hδ : 0≤δ) (hδa : 8*(a+1)*δ≤1) (hT : 4≤δ*R) :
    let z := besselAffineFrameDiskPoint s R (longEndpoint start δ R)
    BesselUnitConnectionHalf start (-z) ∧ 2≤|z.im| ∧ δ*R/2≤|z.im| := by
  dsimp only
  let z := besselAffineFrameDiskPoint s R (longEndpoint start δ R)
  have ht : |longEndpoint start δ R|≤δ*R := by
    cases start <;> simp [longEndpoint,abs_of_nonneg (by linarith only [hT] : 0≤δ*R),abs_mul]
  have hd := long_disk_distance ha hR hs hδ hδa ht
  have hr : |z.im-longEndpoint start δ R|≤1/4 := by
    simpa only [Complex.sub_im,besselFramePerturbationPoint,Complex.add_im,Complex.neg_im,
      Complex.ofReal_im,Complex.mul_im,I_re,I_im,Complex.ofReal_re,zero_mul,one_mul,zero_add,neg_zero] using
      (Complex.abs_im_le_norm (besselAffineFrameDiskPoint s R (longEndpoint start δ R)-
        besselFramePerturbationPoint 1 (longEndpoint start δ R))).trans hd
  have hr' := abs_le.mp hr
  cases start
  · have hz : 0<z.im := by simp only [longEndpoint,Bool.false_eq_true,if_false] at hr';linarith only [hr'.1,hT]
    refine ⟨?_,?_,?_⟩
    · simpa only [BesselUnitConnectionHalf,Bool.false_eq_true,if_false,Complex.neg_im] using neg_neg_of_pos hz
    · rw [abs_of_pos hz];simp only [longEndpoint,Bool.false_eq_true,if_false] at hr';linarith only [hr'.1,hT]
    · rw [abs_of_pos hz];simp only [longEndpoint,Bool.false_eq_true,if_false] at hr';linarith only [hr'.1,hT]
  · have hz : z.im<0 := by simp only [longEndpoint,if_true] at hr';linarith only [hr'.2,hT]
    refine ⟨?_,?_,?_⟩
    · simpa only [BesselUnitConnectionHalf,if_true,Complex.neg_im] using neg_pos.mpr hz
    · rw [abs_of_neg hz];simp only [longEndpoint,if_true] at hr';linarith only [hr'.2,hT]
    · rw [abs_of_neg hz];simp only [longEndpoint,if_true] at hr';linarith only [hr'.2,hT]

theorem long_endpoint_units (first start b : Bool) {a R δ : ℝ} {s : ℂ}
    (ha : 0≤a) (hR : besselAffineFrameDiskCutoff a≤R) (hs : ‖s+(R:ℂ)‖≤a)
    (hδ : 0≤δ) (hδa : 8*(a+1)*δ≤1) (hT : 4≤δ*R) :
    let z := besselAffineFrameDiskPoint s R (longEndpoint start δ R)
    ‖besselFramePerturbationRow first b z-besselAffineFrameLeading first start b z‖≤
      horizonCriticalTransferEndpointConstant/(δ*R) := by
  dsimp only
  have hh := long_endpoint_height start ha hR hs hδ hδa hT
  have hp : 0<R := zero_lt_one.trans_le (bessel_affine_frame_cutoff_scalar ha hR).1
  have ht := long_endpoint_mem start (by linarith only [hT] : 0≤δ*R)
  have hz := long_disk_strip ha hR hs hδ hδa
    (abs_le.mpr (by simpa only [window,mem_Icc,neg_mul] using ht))
  have hr : |(besselAffineFrameDiskPoint s R (longEndpoint start δ R)).re|≤2 :=
    abs_le.mpr ⟨hz.1,by linarith only [hz.2]⟩
  exact (bessel_affine_frame_actual_unit_rows first start b hr hh.2.1 hh.1).trans
    (bessel_affine_frame_unit_error_bound (by linarith only [hT] : 0<δ*R) hr hh.2.1 hh.2.2)

theorem long_endpoint_frame_error (start : Bool) {a R δ : ℝ} {s : ℂ}
    (ha : 0≤a) (hR : besselAffineFrameDiskCutoff a≤R) (hs : ‖s+(R:ℂ)‖≤a)
    (hδ : 0≤δ) (hδa : 8*(a+1)*δ≤1) (hT : 4≤δ*R) :
    let z := besselAffineFrameDiskPoint s R (longEndpoint start δ R)
    ‖besselFramePerturbationFrame z-horizonCriticalTransferLeadingFrame start z‖≤
      2*horizonCriticalTransferEndpointConstant/(δ*R) := by
  dsimp only
  let z := besselAffineFrameDiskPoint s R (longEndpoint start δ R)
  have hh (first b : Bool) : ‖besselFramePerturbationRow first b z-besselAffineFrameLeading first start b z‖≤
      horizonCriticalTransferEndpointConstant/(δ*R) := long_endpoint_units first start b ha hR hs hδ hδa hT
  have he : besselFramePerturbationFrame z-horizonCriticalTransferLeadingFrame start z=
      horizonCriticalTransferMatrix
        (besselFramePerturbationRow false false z-besselAffineFrameLeading false start false z)
        (besselFramePerturbationRow false true z-besselAffineFrameLeading false start true z)
        (besselFramePerturbationRow true false z-besselAffineFrameLeading true start false z)
        (besselFramePerturbationRow true true z-besselAffineFrameLeading true start true z) := by
    apply ContinuousLinearMap.ext
    intro v
    apply Prod.ext <;> simp only [ContinuousLinearMap.sub_apply,bessel_frame_perturbation_frame_apply,
      horizon_critical_transfer_leading_frame_apply,horizon_critical_transfer_matrix_apply,
      besselFramePerturbationRow,if_true,Bool.false_eq_true,if_false] <;> simp only [Prod.fst_sub,Prod.snd_sub] <;> ring
  rw [he]
  apply horizon_critical_transfer_matrix_norm _ _ _ _ _ (by
    have hc:=horizon_critical_transfer_endpoint_constant_nonneg;positivity)
  · convert add_le_add (hh false false) (hh false true) using 1 <;> ring
  · convert add_le_add (hh true false) (hh true true) using 1 <;> ring

end RWZ.QNMFirstCorrection
