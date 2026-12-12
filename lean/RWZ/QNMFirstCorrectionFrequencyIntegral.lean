import RWZ.QNMFirstCorrectionFrequency
import RWZ.QNMFirstCorrectionInteraction

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric MeasureTheory intervalIntegral
open scoped Topology

noncomputable def centerProfileIntegral (ell : ℕ) (R δ : ℝ) :
    BesselFramePerturbationState →L[ℂ] BesselFramePerturbationState :=
  ∫t in (-δ*R)..(δ*R),centerInteraction ell R t

theorem center_interaction_eq (ell : ℕ) (R t : ℝ) :
    centerInteraction ell R t=besselAffineFrameInteraction (-1) I (firstPotential ell R) t := by
  rw [interaction_factor]
  simp [centerInteraction,besselFramePerturbationPoint,besselAffineFramePoint]

theorem center_interaction_continuous (ell : ℕ) (R : ℝ) : Continuous (centerInteraction ell R) := by
  have hh := bessel_affine_frame_interaction_continuousOn (-1) I (S:=univ)
    (by intro t _;left;simp [besselAffineFramePoint]) (first_potential_continuous ell R).continuousOn
  have hh' : Continuous (besselAffineFrameInteraction (-1) I (firstPotential ell R)) :=
    continuous_iff_continuousAt.mpr (fun t=>(hh t (mem_univ t)).continuousAt (by simp))
  exact hh'.congr (fun t=>(center_interaction_eq ell R t).symm)

theorem half_weight_long_integral {R δ : ℝ} (hR : 1≤R) (hδ : 0≤δ) (hδ1 : δ≤1) :
    (∫t in (-δ*R)..(δ*R),halfWeight t)≤8*sqrt R := by
  have hRp : 0<R := zero_lt_one.trans_le hR
  have hDR : 0≤δ*R := mul_nonneg hδ hRp.le
  have hroot : sqrt (1+δ*R)≤2*sqrt R := by
    apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity : 0≤2*sqrt R)).mp
    rw [sq_sqrt (by positivity : 0≤1+δ*R),mul_pow,sq_sqrt hRp.le]
    have hm := mul_le_mul_of_nonneg_right hδ1 hRp.le
    nlinarith only [hm,hR]
  have he := half_weight_integral hDR
  have he' : (∫t in (-δ*R)..(δ*R),halfWeight t)=4*(sqrt (1+δ*R)-1) := by
    simpa only [neg_mul] using he
  rw [he']
  linarith only [hroot]

/-- Uniform on the whole frequency disk. The actual spatial path variation
is integrated against L1 halfWeight, yielding O(1/R), not a length error. -/
theorem frequency_profile_integral_error (ell : ℕ) {a R δ : ℝ} {s : ℂ}
    (ha : 0≤a) (hR : besselAffineFrameDiskCutoff a≤R)
    (hs : ‖s+(R:ℂ)‖≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (hδa : 8*(a+1)*δ≤1) :
    ‖firstProfileIntegral ell s R δ-centerProfileIntegral ell R δ‖≤
      (96*a*besselAffineFrameBound^2*firstAmplitude ell)/R := by
  have hR1 := (bessel_affine_frame_cutoff_scalar ha hR).1
  have hRp : 0<R := zero_lt_one.trans_le hR1
  have hbc : -δ*R≤δ*R := by nlinarith only [hδ,hRp]
  let f := besselAffineFrameInteraction (s/(R:ℂ)) (besselAffineFrameDiskTangent s R) (firstProfile ell s R)
  let g := centerInteraction ell R
  let C := 12*a*besselAffineFrameBound^2*firstAmplitude ell/(R*sqrt R)
  have hC : 0≤C := by have hp:=first_amplitude_nonneg ell;dsimp [C];positivity
  have hstrip := long_path_strip ha hR hs hδ hδa
  have hf : ContinuousOn f (uIcc (-δ*R) (δ*R)) := by
    rw [uIcc_of_le hbc]
    exact bessel_affine_frame_interaction_continuousOn _ _
      (fun t ht=>bessel_affine_frame_strip_reflected_slit (hstrip t ht))
      (first_profile_continuous ell s R).continuousOn
  have hg : Continuous g := center_interaction_continuous ell R
  have hfi : IntervalIntegrable f volume (-δ*R) (δ*R) := hf.intervalIntegrable
  have hgi : IntervalIntegrable g volume (-δ*R) (δ*R) := hg.intervalIntegrable _ _
  have hpoint (t : ℝ) (ht : t∈Icc (-δ*R) (δ*R)) : ‖f t-g t‖≤C*halfWeight t := by
    have hb := frequency_interaction_bound ell ha hR hs hδ hδa ht
    have hweight := right_point_inverse_half_weight t
    have hp : 0≤6*a*besselAffineFrameBound^2*firstAmplitude ell/(R*sqrt R) := by
      have hh := first_amplitude_nonneg ell;positivity
    calc
      _≤(6*a*besselAffineFrameBound^2*firstAmplitude ell)/(R*sqrt R*sqrt ‖rightPoint t‖) := hb
      _=(6*a*besselAffineFrameBound^2*firstAmplitude ell/(R*sqrt R))*(1/sqrt ‖rightPoint t‖) := by ring
      _≤(6*a*besselAffineFrameBound^2*firstAmplitude ell/(R*sqrt R))*(2*halfWeight t) :=
        mul_le_mul_of_nonneg_left hweight hp
      _=C*halfWeight t := by dsimp [C];ring
  unfold firstProfileIntegral centerProfileIntegral
  change ‖(∫t in (-δ*R)..(δ*R),f t)-(∫t in (-δ*R)..(δ*R),g t)‖≤_
  rw [←intervalIntegral.integral_sub hfi hgi]
  calc
    _≤∫t in (-δ*R)..(δ*R),‖f t-g t‖ := intervalIntegral.norm_integral_le_integral_norm hbc
    _≤∫t in (-δ*R)..(δ*R),C*halfWeight t :=
      intervalIntegral.integral_mono_on hbc (hf.sub hg.continuousOn).norm.intervalIntegrable
        ((continuous_const.mul half_weight_continuous).intervalIntegrable _ _) hpoint
    _=C*(∫t in (-δ*R)..(δ*R),halfWeight t) := intervalIntegral.integral_const_mul _ _
    _≤C*(8*sqrt R) := mul_le_mul_of_nonneg_left (half_weight_long_integral hR1 hδ hδ1) hC
    _=(96*a*besselAffineFrameBound^2*firstAmplitude ell)/R := by
      dsimp [C]
      field_simp
      ring

end RWZ.QNMFirstCorrection
