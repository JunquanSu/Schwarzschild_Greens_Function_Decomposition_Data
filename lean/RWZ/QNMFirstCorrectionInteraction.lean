import RWZ.QNMFirstCorrectionRemainder
import RWZ.QNMFirstCorrectionFlow

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology

theorem interaction_sub (z0 d : ℂ) (q p : ℝ→ℂ) (t : ℝ) :
    besselAffineFrameInteraction z0 d q t-besselAffineFrameInteraction z0 d p t=
      besselAffineFrameInteraction z0 d (fun u=>q u-p u) t := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.sub_apply,bessel_affine_frame_interaction_apply,Prod.mk_sub_mk]
  apply Prod.ext <;> dsimp only <;> ring

noncomputable def firstProfileIntegral (ell : ℕ) (s : ℂ) (R δ : ℝ) :
    BesselFramePerturbationState →L[ℂ] BesselFramePerturbationState :=
  ∫u in (-δ*R)..(δ*R),besselAffineFrameInteraction (s/(R:ℂ))
    (besselAffineFrameDiskTangent s R) (firstProfile ell s R) u

/-- Replacing the actual finite first integral by the actual first profile
costs O(1/R). Every source constant is derived from the physical potential. -/
theorem first_integral_profile_error (ell : ℕ) (hell : 2≤ell) :
    ∃B ξ : ℝ,0<B ∧ 0<ξ ∧ ∀(R δ a : ℝ) (s : ℂ),
      0≤a → besselAffineFrameDiskCutoff a≤R → 0≤δ → δ≤1 → 8*(a+1)*δ≤1 →
      ‖s+(R:ℂ)‖≤a → (∀t∈window δ R,‖rightPoint t‖<ξ^2*R/2) →
      ‖firstActualIntegral ell s R δ (δ*R)-firstProfileIntegral ell s R δ‖≤
        (256*besselAffineFrameBound^2*B)/R := by
  obtain ⟨B,ξ,hB,hξ,hb⟩ := actual_remainder_l1 ell hell
  refine ⟨B,ξ,hB,hξ,?_⟩
  intro R δ a s ha hR hδ hδ1 hδa hs hlocal
  have hR1 := (bessel_affine_frame_cutoff_scalar ha hR).1
  have hRp : 0<R := zero_lt_one.trans_le hR1
  have hs0 : s≠0 := by
    have hh := (bessel_affine_frame_disk_ratio ha hR hs).1
    intro he
    simp [he] at hh
    norm_num at hh
  have hbc : -δ*R≤δ*R := by nlinarith only [hδ,hRp]
  let q := criticalCollarCoefficient ell s R
  let p := firstProfile ell s R
  let z0 := s/(R:ℂ)
  let d := besselAffineFrameDiskTangent s R
  have hstrip := long_path_strip ha hR hs hδ hδa
  have hslit (u : ℝ) (hu : u∈Icc (-δ*R) (δ*R)) : -besselAffineFramePoint z0 d u∈Complex.slitPlane :=
    bessel_affine_frame_strip_reflected_slit (hstrip u hu)
  have hq : Continuous q := critical_collar_coefficient_continuous ell hell hRp hs0
  have hp : Continuous p := first_profile_continuous ell s R
  have hdiff : Continuous (fun u=>q u-p u) := hq.sub hp
  have hc := bessel_affine_frame_interaction_continuousOn z0 d hslit hdiff.continuousOn
  have hcu : ContinuousOn (besselAffineFrameInteraction z0 d (fun u=>q u-p u))
      (uIcc (-δ*R) (δ*R)) := by simpa only [uIcc_of_le hbc] using hc
  have hfirstq : IntervalIntegrable (besselAffineFrameInteraction z0 d q) volume (-δ*R) (δ*R) :=
    (show ContinuousOn (besselAffineFrameInteraction z0 d q) (uIcc (-δ*R) (δ*R)) by
      simpa only [uIcc_of_le hbc] using bessel_affine_frame_interaction_continuousOn z0 d hslit hq.continuousOn).intervalIntegrable
  have hfirstp : IntervalIntegrable (besselAffineFrameInteraction z0 d p) volume (-δ*R) (δ*R) :=
    (show ContinuousOn (besselAffineFrameInteraction z0 d p) (uIcc (-δ*R) (δ*R)) by
      simpa only [uIcc_of_le hbc] using bessel_affine_frame_interaction_continuousOn z0 d hslit hp.continuousOn).intervalIntegrable
  have hnorm (u : ℝ) (hu : u∈Icc (-δ*R) (δ*R)) :
      ‖besselAffineFrameInteraction z0 d (fun u=>q u-p u) u‖≤
        (4*besselAffineFrameBound^2)*‖q u-p u‖ := by
    have he := bessel_affine_frame_interaction_bound z0 d (fun u=>q u-p u) u (hstrip u hu)
    have hd := bessel_affine_frame_disk_tangent_bound ha hR hs
    have hm := mul_le_mul_of_nonneg_left hd
      (show 0≤2*besselAffineFrameBound^2*‖q u-p u‖ by positivity)
    exact he.trans (by nlinarith only [hm])
  unfold firstActualIntegral firstProfileIntegral
  change ‖(∫u in (-δ*R)..(δ*R),besselAffineFrameInteraction z0 d q u)-
    (∫u in (-δ*R)..(δ*R),besselAffineFrameInteraction z0 d p u)‖≤_
  rw [←intervalIntegral.integral_sub hfirstq hfirstp]
  simp_rw [interaction_sub]
  calc
    _≤∫u in (-δ*R)..(δ*R),‖besselAffineFrameInteraction z0 d (fun u=>q u-p u) u‖ :=
      intervalIntegral.norm_integral_le_integral_norm hbc
    _≤∫u in (-δ*R)..(δ*R),(4*besselAffineFrameBound^2)*‖q u-p u‖ :=
      intervalIntegral.integral_mono_on hbc hcu.norm.intervalIntegrable
        ((continuous_const.mul hdiff.norm).intervalIntegrable _ _) hnorm
    _=(4*besselAffineFrameBound^2)*(∫u in (-δ*R)..(δ*R),‖q u-p u‖) := intervalIntegral.integral_const_mul _ _
    _≤(4*besselAffineFrameBound^2)*(64*B/R) :=
      mul_le_mul_of_nonneg_left (hb R δ a s hR1 hδ hδ1
        (bessel_affine_frame_cutoff_two_radius ha hR).2 hs hlocal) (by positivity)
    _=(256*besselAffineFrameBound^2*B)/R := by ring

end RWZ.QNMFirstCorrection
