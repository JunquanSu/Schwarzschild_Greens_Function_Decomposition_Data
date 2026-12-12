import RWZ.QNMFirstCorrectionHorizonAsymptotic
import RWZ.QNMFirstCorrectionSubwindow
import RWZ.QNMFirstCorrectionProfileConsumer

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric MeasureTheory
open scoped Topology

/-- ACTUAL physical LEFT horizon critical first variation, on whole fixed frequency
disks, with O(1/R) remainder. Same ordered interaction, actual Laurent
potential, actual normalized Bessel columns. No desired first coefficient,
physical q bound, endpoint choice or estimate is a premise. -/
theorem actual_horizon_critical_first_operator (ell : ℕ) (hell : 2≤ell) {a : ℝ} (ha : 0≤a) :
    ∃δ R0 C : ℝ,0<δ ∧ δ≤1 ∧ 8*(a+1)*δ≤1 ∧ 0<R0 ∧ 0<C ∧
      ∀R : ℝ,R0≤R → ∀s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖longCoordinates s R δ (horizonCriticalCoefficient ell s R) (δ*R)-
        ContinuousLinearMap.id ℂ BesselFramePerturbationState-
        (1/(sqrt R:ℂ)) • horizonFirstMatrix ell‖≤C/R := by
  obtain ⟨δ0,Rq,Cq,hδ0,hδ01,hδ0a,hRq,hCq,hq⟩ := horizon_ordered_first_variation_subwindow ell hell ha
  obtain ⟨B,ξ,hB,hξ,hsource⟩ := horizon_integral_profile_error ell hell
  let δ := min δ0 (ξ^2/8)
  have hδ : 0<δ := lt_min hδ0 (by positivity)
  have hδle : δ≤δ0 := min_le_left _ _
  have hδ1 : δ≤1 := hδle.trans hδ01
  have hδa : 8*(a+1)*δ≤1 := (mul_le_mul_of_nonneg_left hδle (by positivity)).trans hδ0a
  obtain ⟨Cp,hCp,hprofile⟩ := horizon_whole_disk_first_profile ell ha hδ hδ1 hδa
  let Cs := 256*besselAffineFrameBound^2*B
  have hCs : 0<Cs := by
    have hF : 0<besselAffineFrameBound := zero_lt_one.trans_le bessel_affine_frame_bound_spec.1
    dsimp [Cs];positivity
  let R0 := max Rq (max (besselAffineFrameDiskCutoff a) (1/δ))
  refine ⟨δ,R0,Cq+Cs+Cp,hδ,hδ1,hδa,hRq.trans_le (le_max_left _ _),by positivity,?_⟩
  intro R hR s hs
  have hRqR : Rq≤R := (le_max_left _ _).trans hR
  have hRg : besselAffineFrameDiskCutoff a≤R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hRd : 1/δ≤R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hRp : 0<R := hRq.trans_le hRqR
  have hend : δ*R∈window δ R := ⟨by nlinarith only [hδ,hRp],le_refl _⟩
  let U := longCoordinates s R δ (horizonCriticalCoefficient ell s R) (δ*R)
  let A := horizonFirstActualIntegral ell s R δ (δ*R)
  let P := horizonProfileIntegral ell s R δ
  let F := (1/(sqrt R:ℂ)) • horizonFirstMatrix ell
  have hquad : ‖U-ContinuousLinearMap.id ℂ BesselFramePerturbationState-A‖≤Cq/R :=
    hq R hRqR s hs δ hδ hδle (δ*R) hend
  have hsource' : ‖A-P‖≤Cs/R := hsource R δ a s ha hRg hδ.le hδ1 hδa hs
    (window_local_radius hξ hδ (min_le_right _ _) hRd)
  have hprofile' : ‖P-F‖≤Cp/R := hprofile R hRg hRd s hs
  have hAF : ‖A-F‖≤(Cs+Cp)/R :=
    (norm_sub_le_norm_sub_add_norm_sub A P F).trans ((add_le_add hsource' hprofile').trans_eq (by ring))
  have hid : U-ContinuousLinearMap.id ℂ BesselFramePerturbationState-F=
      (U-ContinuousLinearMap.id ℂ BesselFramePerturbationState-A)+(A-F) := by abel
  change ‖U-ContinuousLinearMap.id ℂ BesselFramePerturbationState-F‖≤_
  rw [hid]
  exact (norm_add_le _ _).trans ((add_le_add hquad hAF).trans_eq (by ring))

end RWZ.QNMFirstCorrection
