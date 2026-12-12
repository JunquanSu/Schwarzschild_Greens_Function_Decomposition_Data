import RWZ.QNMFirstCorrectionKick
import RWZ.QNMFirstCorrectionRemainder

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric MeasureTheory
open scoped Topology

noncomputable def frequencyJacobian (s : ℂ) (R : ℝ) : ℂ := -I*(R:ℂ)/s
noncomputable def centerInteraction (ell : ℕ) (R t : ℝ) :
    BesselFramePerturbationState →L[ℂ] BesselFramePerturbationState :=
  (I*firstPotential ell R t) • liftedKick (besselFramePerturbationPoint 1 t)

theorem profile_interaction_factor (ell : ℕ) {R : ℝ} {s : ℂ}
    (hR : 0<R) (hs : s≠0) (t : ℝ) :
    besselAffineFrameInteraction (s/(R:ℂ)) (besselAffineFrameDiskTangent s R)
      (firstProfile ell s R) t=
      (frequencyJacobian s R*firstPotential ell R t) • liftedKick (besselAffineFrameDiskPoint s R t) := by
  rw [interaction_factor,←bessel_affine_frame_disk_point_affine]
  congr 1
  unfold firstProfile frequencyJacobian besselAffineFrameDiskTangent
  field_simp [hs,Complex.ofReal_ne_zero.mpr hR.ne']
  ring

theorem frequency_jacobian_error {a R : ℝ} {s : ℂ} (ha : 0≤a) (hR : 0<R)
    (hcut : 2*a≤R) (hs : ‖s+(R:ℂ)‖≤a) : ‖frequencyJacobian s R-I‖≤2*a/R := by
  have hn := critical_collar_frequency_lower hcut hs
  have hnp : 0<‖s‖ := (show 0<R/2 by linarith only [hR]).trans_le hn
  have hs0 : s≠0 := norm_pos_iff.mp hnp
  have he : frequencyJacobian s R-I= -I*((s+(R:ℂ))/s) := by
    unfold frequencyJacobian
    field_simp [hs0]
    ring
  rw [he,norm_mul,norm_neg,norm_I,one_mul,norm_div]
  exact (div_le_div_of_nonneg_right hs hnp.le).trans
    ((div_le_div_of_nonneg_left ha (by positivity) hn).trans_eq (by ring))

/-- Whole-frequency-disk path variation is smaller than first order.
The proof differentiates actual spatial columns and keeps the original
first-profile denominator; no sqrt(product) branch shortcut is needed. -/
theorem frequency_interaction_bound (ell : ℕ) {a R δ t : ℝ} {s : ℂ}
    (ha : 0≤a) (hR : besselAffineFrameDiskCutoff a≤R)
    (hs : ‖s+(R:ℂ)‖≤a) (hδ : 0≤δ) (hδa : 8*(a+1)*δ≤1) (ht : t∈window δ R) :
    ‖besselAffineFrameInteraction (s/(R:ℂ)) (besselAffineFrameDiskTangent s R)
      (firstProfile ell s R) t-centerInteraction ell R t‖≤
      (6*a*besselAffineFrameBound^2*firstAmplitude ell)/(R*sqrt R*sqrt ‖rightPoint t‖) := by
  have hRp : 0<R := zero_lt_one.trans_le (bessel_affine_frame_cutoff_scalar ha hR).1
  have hR2 := (bessel_affine_frame_cutoff_two_radius ha hR).2
  have hn := critical_collar_frequency_lower hR2 hs
  have hs0 : s≠0 := norm_pos_iff.mp ((show 0<R/2 by linarith only [hRp]).trans_le hn)
  have hta : |t|≤δ*R := abs_le.mpr (by simpa only [window,mem_Icc,neg_mul] using ht)
  have hdist := long_disk_distance ha hR hs hδ hδa hta
  have hstrip := long_disk_strip ha hR hs hδ hδa hta
  let z := besselAffineFrameDiskPoint s R t
  let z0 := besselFramePerturbationPoint 1 t
  let p := firstPotential ell R t
  let j := frequencyJacobian s R
  have hK : 0≤2*besselAffineFrameBound^2 := by positivity
  have hk : ‖liftedKick z‖≤2*besselAffineFrameBound^2 := lifted_kick_bound hstrip
  have hd : ‖liftedKick z-liftedKick z0‖≤(2*besselAffineFrameBound^2)*(a/R)*‖rightPoint t‖ :=
    (lifted_kick_lipschitz t hdist).trans (by
      have he := mul_le_mul_of_nonneg_left (disk_distance_weighted hRp hs t) hK
      simpa only [rightPoint,mul_assoc,z,z0] using he)
  have hj : ‖j-I‖≤2*a/R := frequency_jacobian_error ha hRp hR2 hs
  rw [profile_interaction_factor ell hRp hs0]
  change ‖(j*p) • liftedKick z-(I*p) • liftedKick z0‖≤_
  have he : (j*p) • liftedKick z-(I*p) • liftedKick z0=
      ((j-I)*p) • liftedKick z+(I*p) • (liftedKick z-liftedKick z0) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply]
    apply Prod.ext <;> simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring
  rw [he]
  have hb : ‖((j-I)*p) • liftedKick z+(I*p) • (liftedKick z-liftedKick z0)‖≤
      (6*a*besselAffineFrameBound^2*‖rightPoint t‖/R)*‖p‖ := by
    have hfirst : ‖((j-I)*p) • liftedKick z‖≤((2*a/R)*‖p‖)*(2*besselAffineFrameBound^2) := by
      exact (norm_smul_le ((j-I)*p) (liftedKick z)).trans (by
        rw [norm_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hj (norm_nonneg p)) hk (norm_nonneg _) (by positivity))
    have hsecond : ‖(I*p) • (liftedKick z-liftedKick z0)‖≤
        ‖p‖*((2*besselAffineFrameBound^2)*(a/R)*‖rightPoint t‖) := by
      exact (norm_smul_le (I*p) (liftedKick z-liftedKick z0)).trans (by
        rw [norm_mul,norm_I,one_mul]
        exact mul_le_mul_of_nonneg_left hd (norm_nonneg p))
    have hn1 := right_point_norm_lower t
    have haR : 0≤a/R := div_nonneg ha hRp.le
    have hsmall : 4*(a/R)*besselAffineFrameBound^2*‖p‖≤
        4*(a/R)*besselAffineFrameBound^2*‖p‖*‖rightPoint t‖ :=
      by simpa only [mul_one] using mul_le_mul_of_nonneg_left hn1
          (show 0≤4*(a/R)*besselAffineFrameBound^2*‖p‖ by positivity)
    apply (norm_add_le _ _).trans
    calc
      _≤((2*a/R)*‖p‖)*(2*besselAffineFrameBound^2)+
          ‖p‖*((2*besselAffineFrameBound^2)*(a/R)*‖rightPoint t‖) := add_le_add hfirst hsecond
      _=4*(a/R)*besselAffineFrameBound^2*‖p‖+
          2*(a/R)*besselAffineFrameBound^2*‖p‖*‖rightPoint t‖ := by ring
      _≤4*(a/R)*besselAffineFrameBound^2*‖p‖*‖rightPoint t‖+
          2*(a/R)*besselAffineFrameBound^2*‖p‖*‖rightPoint t‖ := add_le_add_right hsmall _
      _=(6*a*besselAffineFrameBound^2*‖rightPoint t‖/R)*‖p‖ := by ring
  have hw := first_potential_weighted ell hRp t
  have hnp : 0<‖rightPoint t‖ := zero_lt_one.trans_le (right_point_norm_lower t)
  have hden : 0<R*sqrt R*sqrt ‖rightPoint t‖ := by positivity
  apply (le_div_iff₀ hden).mpr
  have hh := mul_le_mul_of_nonneg_left hb hden.le
  have hid : (R*sqrt R*sqrt ‖rightPoint t‖)*
      ((6*a*besselAffineFrameBound^2*‖rightPoint t‖/R)*‖p‖)=
      (6*a*besselAffineFrameBound^2)*((sqrt R*‖rightPoint t‖*sqrt ‖rightPoint t‖)*‖p‖) := by
    field_simp
    ring
  rw [hid,hw] at hh
  simpa only [mul_comm] using hh

end RWZ.QNMFirstCorrection
