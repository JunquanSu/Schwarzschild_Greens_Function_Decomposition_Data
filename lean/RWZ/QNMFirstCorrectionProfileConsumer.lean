import RWZ.QNMFirstCorrectionPhysical
import RWZ.QNMFirstCorrectionInteraction
import RWZ.QNMFirstCorrectionSubwindow

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric MeasureTheory ExteriorMatchingEndpoint
open scoped Topology

theorem window_local_radius {ξ δ R : ℝ} (hξ : 0<ξ) (hδ : 0<δ)
    (hδξ : δ≤ξ^2/8) (hR : 1/δ≤R) :
    ∀t∈window δ R,‖rightPoint t‖<ξ^2*R/2 := by
  have hRp : 0<R := (one_div_pos.mpr hδ).trans_le hR
  have hδR : 1≤δ*R := by have hh := (div_le_iff₀ hδ).mp hR; nlinarith only [hh]
  intro t ht
  have htAbs : |t|≤δ*R := abs_le.mpr (by simpa only [window,mem_Icc,neg_mul] using ht)
  have hD : ‖rightPoint t‖≤1+|t| := by
    simpa [rightPoint,norm_mul] using norm_sub_le (1:ℂ) (I*(t:ℂ))
  have hh : 2*δ*R≤ξ^2*R/4 := by
    nlinarith only [mul_le_mul_of_nonneg_right hδξ hRp.le]
  have hpos : 0<ξ^2*R := mul_pos (sq_pos_of_pos hξ) hRp
  nlinarith only [hD,htAbs,hδR,hh,hpos]

theorem actual_seed_uniform (ell : ℕ) (hell : 2≤ell) {a : ℝ} (ha : 0<a) :
    ∃M : ℝ,0<M ∧ ∀(R δ : ℝ) (s : ℂ),
      besselAffineFrameDiskCutoff a≤R → ‖s+(R:ℂ)‖≤a →
      0<δ → δ≤1 → 8*(a+1)*δ≤1 →
      ‖actualInitialCoordinates ell a R farHeight δ s‖≤M := by
  obtain ⟨M,hM,hm⟩ := transfer_state_uniform ell hell ha
  have hF : 0<besselAffineFrameBound := zero_lt_one.trans_le bessel_affine_frame_bound_spec.1
  refine ⟨besselAffineFrameBound*M,mul_pos hF hM,?_⟩
  intro R δ s hR hs hδ hδ1 hδa
  have hRp : 0<R := zero_lt_one.trans_le (bessel_affine_frame_cutoff_scalar ha.le hR).1
  have hstart : -δ*R∈window δ R := ⟨le_refl _,by nlinarith only [hδ,hRp]⟩
  have hstrip := long_path_strip ha.le hR hs hδ.le hδa (-δ*R) hstart
  change BesselAffineFrameStrip (besselAffineFramePoint (s/(R:ℂ)) (affineBesselSpeed s R) (-δ*R)) at hstrip
  rw [affine_frame_point_dictionary] at hstrip
  exact ((besselFramePerturbationInverse (affineBesselPoint s R (-δ*R))).le_opNorm _).trans
    (mul_le_mul (bessel_affine_frame_operator_bounds hstrip).2
      (hm R δ (-δ*R) s (geometry_cutoff_eight ha.le hR) hs hδ.le hδ1 hstart)
      (norm_nonneg _) hF.le)

/-- The actual selected UP state, not a newly assigned perturbed solution,
has this explicit first-POTENTIAL integral and an absolute O(1/R) remainder.
Its limiting Bessel/Stokes matrix is a separate theorem, not a premise here. -/
theorem physical_UP_first_profile (ell : ℕ) (hell : 2≤ell) {a : ℝ} (ha : 0<a) :
    ∃δ R0 C : ℝ,0<δ ∧ δ≤1 ∧ 8*(a+1)*δ≤1 ∧ 0<R0 ∧ 0<C ∧
      ∀R : ℝ,R0≤R → ∀s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖actualCoordinates ell a R farHeight s (δ*R)-actualInitialCoordinates ell a R farHeight δ s-
        firstProfileIntegral ell s R δ (actualInitialCoordinates ell a R farHeight δ s)‖≤C/R := by
  obtain ⟨δ0,Rq,Cq,hδ0,hδ01,hδ0a,hRq,hCq,hq⟩ :=
    actual_ordered_first_variation_subwindow ell hell ha.le
  obtain ⟨B,ξ,hB,hξ,hprofile⟩ := first_integral_profile_error ell hell
  obtain ⟨M,hM,hm⟩ := actual_seed_uniform ell hell ha
  let δ := min δ0 (ξ^2/8)
  have hδ : 0<δ := lt_min hδ0 (by positivity)
  have hδle : δ≤δ0 := min_le_left _ _
  have hδ1 : δ≤1 := hδle.trans hδ01
  have hδa : 8*(a+1)*δ≤1 :=
    (mul_le_mul_of_nonneg_left hδle (by positivity)).trans hδ0a
  let R0 := max Rq (max (besselAffineFrameDiskCutoff a) (1/δ))
  let Cp := 256*besselAffineFrameBound^2*B
  have hCp : 0<Cp := by
    have hF : 0<besselAffineFrameBound := zero_lt_one.trans_le bessel_affine_frame_bound_spec.1
    dsimp [Cp]; positivity
  refine ⟨δ,R0,(Cq+Cp)*M,hδ,hδ1,hδa,hRq.trans_le (le_max_left _ _),by positivity,?_⟩
  intro R hR s hs
  have hRqR : Rq≤R := (le_max_left _ _).trans hR
  have hRg : besselAffineFrameDiskCutoff a≤R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hRd : 1/δ≤R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hRp : 0<R := hRq.trans_le hRqR
  have hend : δ*R∈window δ R := ⟨by nlinarith only [hδ,hRp],le_refl _⟩
  let v := actualInitialCoordinates ell a R farHeight δ s
  have hv : ‖v‖≤M := hm R δ s hRg hs hδ hδ1 hδa
  have hop := hq R hRqR s hs δ hδ hδle (δ*R) hend
  have hpr : ‖firstActualIntegral ell s R δ (δ*R)-firstProfileIntegral ell s R δ‖≤Cp/R :=
    hprofile R δ a s ha.le hRg hδ.le hδ1 hδa hs
      (window_local_radius hξ hδ (min_le_right _ _) hRd)
  have he := ((longCoordinates s R δ (criticalCollarCoefficient ell s R) (δ*R)-
    ContinuousLinearMap.id ℂ BesselFramePerturbationState-firstActualIntegral ell s R δ (δ*R)).le_opNorm v).trans
    (mul_le_mul hop hv (norm_nonneg _) (div_nonneg hCq.le hRp.le))
  have hf := ((firstActualIntegral ell s R δ (δ*R)-firstProfileIntegral ell s R δ).le_opNorm v).trans
    (mul_le_mul hpr hv (norm_nonneg _) (div_nonneg hCp.le hRp.le))
  rw [actual_coordinates_constructor ell hell ha.le hRg hs hδ.le hδa hend]
  have hid : longCoordinates s R δ (criticalCollarCoefficient ell s R) (δ*R) v-v-firstProfileIntegral ell s R δ v =
      (longCoordinates s R δ (criticalCollarCoefficient ell s R) (δ*R) v-v-firstActualIntegral ell s R δ (δ*R) v)+
      (firstActualIntegral ell s R δ (δ*R) v-firstProfileIntegral ell s R δ v) := by abel
  change ‖longCoordinates s R δ (criticalCollarCoefficient ell s R) (δ*R) v-v-firstProfileIntegral ell s R δ v‖≤_
  rw [hid]
  calc
    _≤‖longCoordinates s R δ (criticalCollarCoefficient ell s R) (δ*R) v-v-firstActualIntegral ell s R δ (δ*R) v‖+
        ‖firstActualIntegral ell s R δ (δ*R) v-firstProfileIntegral ell s R δ v‖ := norm_add_le _ _
    _≤(Cq/R)*M+(Cp/R)*M := by
      simpa only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.id_apply] using add_le_add he hf
    _=((Cq+Cp)*M)/R := by ring

end RWZ.QNMFirstCorrection
