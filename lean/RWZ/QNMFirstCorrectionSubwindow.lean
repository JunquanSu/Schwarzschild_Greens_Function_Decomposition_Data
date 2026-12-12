import RWZ.QNMFirstCorrectionFlow

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric MeasureTheory intervalIntegral
open scoped Topology

theorem window_mono {R δ δ0 : ℝ} (hR : 0≤R) (hδ : δ≤δ0) :
    window δ R ⊆ window δ0 R := by
  intro t ht
  have hh := mul_le_mul_of_nonneg_right hδ hR
  change -δ0*R≤t ∧ t≤δ0*R
  constructor <;> nlinarith only [ht.1,ht.2,hh]

/-- Every smaller fixed physical window uses the SAME Volterra constructor. -/
theorem actual_ordered_first_variation_subwindow (ell : ℕ) (hell : 2≤ell) {a : ℝ} (ha : 0≤a) :
    ∃δ0 R0 C : ℝ,0<δ0 ∧ δ0≤1 ∧ 8*(a+1)*δ0≤1 ∧ 0<R0 ∧ 0<C ∧
      ∀R : ℝ,R0≤R → ∀s : ℂ,‖s+(R:ℂ)‖≤a → ∀δ : ℝ,0<δ → δ≤δ0 → ∀t∈window δ R,
        ‖longCoordinates s R δ (criticalCollarCoefficient ell s R) t-
          ContinuousLinearMap.id ℂ BesselFramePerturbationState-
          firstActualIntegral ell s R δ t‖≤C/R := by
  obtain ⟨δ0,Rq,Cq,hδ0,hδ01,hδ0a,hRq,hCq,hq⟩ := actual_long_window ell hell ha
  let K := besselAffineFrameRate Cq
  have hK : 0<K := by
    have hF := bessel_affine_frame_bound_spec.1
    dsimp [K,besselAffineFrameRate]
    positivity
  refine ⟨δ0,max Rq (K^2),K^2,hδ0,hδ01,hδ0a,hRq.trans_le (le_max_left _ _),sq_pos_of_pos hK,?_⟩
  intro R hR s hs δ hδ hδle t ht
  have hRqR : Rq≤R := (le_max_left _ _).trans hR
  have hKsq : K^2≤R := (le_max_right _ _).trans hR
  obtain ⟨hRg,hwhole⟩ := hq R hRqR
  obtain ⟨hqc,hqb⟩ := hwhole s hs
  have hRp : 0<R := hRq.trans_le hRqR
  have hRs : 0<sqrt R := sqrt_pos.mpr hRp
  have hδa : 8*(a+1)*δ≤1 := (mul_le_mul_of_nonneg_left hδle (by positivity)).trans hδ0a
  have hsubset : window δ R ⊆ window δ0 R := window_mono hRp.le hδle
  have hbc : -δ*R≤δ*R := by nlinarith only [hδ,hRp]
  let A := fun u => besselAffineFrameCompletedInteraction
    (s/(R:ℂ)) (besselAffineFrameDiskTangent s R) (-δ*R) (δ*R)
    (criticalCollarCoefficient ell s R) (-δ*R+u)
  have hstrip := long_path_strip ha hRg hs hδ.le hδa
  have hA : Continuous A :=
    (bessel_affine_frame_completed_continuous _ _ hbc hstrip hqc.continuousOn).comp
      (continuous_const.add continuous_id)
  have hmass : besselFramePerturbationMass A (t-(-δ*R))≤K/sqrt R := by
    have hb := bessel_affine_frame_actual_mass_bound (s/(R:ℂ)) (besselAffineFrameDiskTangent s R)
      hbc (show 0≤Cq/sqrt R by positivity) (bessel_affine_frame_disk_tangent_bound ha hRg hs)
      hstrip (long_path_clearance ha hRg hs) hqc.continuousOn
      (fun u hu=> by
        have hh := (hqb u (hsubset hu)).2
        simpa only [←bessel_affine_frame_disk_point_affine] using hh)
      (show t∈Icc (-δ*R) (δ*R) from ht)
    simpa only [A,bessel_affine_frame_rate_frequency,K] using hb
  have hsmall : besselFramePerturbationMass A (t-(-δ*R))≤1 := by
    have hsqr : K≤sqrt R := Real.le_sqrt_of_sq_le hKsq
    exact hmass.trans ((div_le_one hRs).mpr hsqr)
  have htime : 0≤t-(-δ*R) := sub_nonneg.mpr ht.1
  have hmp : 0≤besselFramePerturbationMass A (t-(-δ*R)) := bessel_frame_perturbation_mass_nonneg htime
  have htail := ordered_after_first_quadratic hA htime hsmall
  have hsq := pow_le_pow_left₀ hmp hmass 2
  have hid : (K/sqrt R)^2=K^2/R := by rw [div_pow,sq_sqrt hRp.le]
  rw [hid] at hsq
  have he := htail.trans hsq
  change ‖longCoordinates s R δ (criticalCollarCoefficient ell s R) t-
    ContinuousLinearMap.id ℂ BesselFramePerturbationState-
    propagationTerm A 1 (t-(-δ*R))‖≤K^2/R at he
  rwa [first_actual_integral_term ell s R δ t ht] at he


end RWZ.QNMFirstCorrection
