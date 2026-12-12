import RWZ.QNMFirstCorrectionHorizonWave
import RWZ.HorizonRegularizedLeadingAlgebra

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def correctedHCoordinates (ell : ℕ) (R : ℝ) (s : ℂ) : RadialState :=
  (1-(horizonPeriodLeadingMu s)⁻¹^2,
    2*I*(1-(alpha ell:ℂ)/(sqrt R:ℂ))*(horizonPeriodLeadingMu s)⁻¹)

theorem corrected_horizon_model_residual (ell : ℕ) (R : ℝ) (s : ℂ) :
    horizonPeriodLeadingInverse s (-(1/(R:ℂ)))
      (horizonCorrectedPeriodPhysical ell R s (1,0)-(horizonPeriodLeadingMu s)⁻¹ • ((1,0):RadialState))=
      (horizonRegularizedLeadingE s R/2) •
        (horizonPeriodLeadingMu s-(horizonPeriodLeadingMu s)⁻¹,
          2*I*(1-(alpha ell:ℂ)/(sqrt R:ℂ))) := by
  let X := -(1/(R:ℂ))
  have hi (v : RadialState) : horizonPeriodLeadingInverse s X (horizonPeriodLeadingFrame s X v)=v :=
    congrArg (fun P : RadialState →L[ℂ] RadialState=>P v) (horizon_period_leading_inverse_left s X)
  simp only [horizonCorrectedPeriodPhysical,ContinuousLinearMap.comp_apply,map_sub,map_smul]
  rw [hi]
  simp only [horizonCorrectedPeriodWave,matrix_apply,horizon_period_leading_inverse_apply,
    Prod.fst,Prod.snd,mul_one,mul_zero,add_zero,sub_zero,zero_add,Prod.smul_mk,smul_eq_mul,
    Prod.fst_sub,Prod.snd_sub]
  rw [horizon_regularized_leading_E_dictionary]
  apply Prod.ext <;> simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst,Prod.snd] <;> ring

theorem corrected_horizon_model_normalization (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ)
    (hV : horizonRegularizedLeadingV2 ell hell R s≠0) :
    horizonRegularizedLeadingPrefactor ell hell R s •
      (horizonPeriodLeadingInverse s (-(1/(R:ℂ)))
        (horizonCorrectedPeriodPhysical ell R s (1,0)-(horizonPeriodLeadingMu s)⁻¹ • ((1,0):RadialState)))=
      horizonRegularizedLeadingRatio ell hell R s • correctedHCoordinates ell R s := by
  have hμ := horizon_period_leading_mu_ne_zero s
  rw [corrected_horizon_model_residual]
  simp only [horizonRegularizedLeadingPrefactor,horizonRegularizedLeadingRatio,
    correctedHCoordinates,Prod.smul_mk,smul_eq_mul]
  apply Prod.ext <;> dsimp only <;> field_simp [hμ,hV] <;> ring

theorem corrected_horizon_exact_error (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ)
    (hV : horizonRegularizedLeadingV2 ell hell R s≠0) :
    horizonRegularizedLeadingCoordinates ell hell R s-correctedHCoordinates ell R s=
      horizonRegularizedLeadingPrefactor ell hell R s •
        (horizonPeriodLeadingInverse s (-(1/(R:ℂ)))
          ((horizonMonodromyOperator .axial ell (1/R) s-horizonCorrectedPeriodPhysical ell R s) (1,0)))+
      (horizonRegularizedLeadingRatio ell hell R s-1) • correctedHCoordinates ell R s := by
  rw [horizon_regularized_leading_coordinates_eq,horizon_regularized_leading_opposite_multiplier]
  have he : horizonMonodromyOperator .axial ell (1/R) s (1,0)-
      (horizonPeriodLeadingMu s)⁻¹ • ((1,0):RadialState)=
      (horizonMonodromyOperator .axial ell (1/R) s-horizonCorrectedPeriodPhysical ell R s) (1,0)+
        (horizonCorrectedPeriodPhysical ell R s (1,0)-(horizonPeriodLeadingMu s)⁻¹ • ((1,0):RadialState)) := by
    simp only [ContinuousLinearMap.sub_apply]
    abel
  rw [he,map_add,smul_add,corrected_horizon_model_normalization ell hell R s hV,sub_smul,one_smul]
  abel

theorem half_scalar_bound (c : ℂ) {R : ℝ} (hR : 1≤R) : ‖c/(sqrt R:ℂ)‖≤‖c‖ := by
  have hs : 1≤sqrt R := by simpa using sqrt_le_sqrt hR
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg R)]
  exact div_le_self (norm_nonneg _) hs

theorem corrected_horizon_target_bound (ell : ℕ) {a R : ℝ} {s : ℂ}
    (hR : 1≤R) (him : |s.im|≤a) :
    ‖correctedHCoordinates ell R s‖≤horizonRegularizedLeadingTargetBound a+
      2*‖(alpha ell:ℂ)‖*horizonRegularizedLeadingPhaseBound a := by
  let F := horizonRegularizedLeadingPhaseBound a
  have hF : 0≤F := (Real.exp_pos _).le
  have hid : correctedHCoordinates ell R s-horizonRegularizedLeadingTarget s=
      (0,-2*I*((alpha ell:ℂ)/(sqrt R:ℂ))*(horizonPeriodLeadingMu s)⁻¹) := by
    apply Prod.ext <;> simp only [correctedHCoordinates,horizonRegularizedLeadingTarget,
      Prod.fst_sub,Prod.snd_sub,Prod.fst,Prod.snd] <;> ring
  have he : ‖correctedHCoordinates ell R s-horizonRegularizedLeadingTarget s‖≤2*‖(alpha ell:ℂ)‖*F := by
    rw [hid,Prod.norm_def,norm_zero,norm_mul,norm_mul,norm_mul,norm_neg,norm_I,Complex.norm_ofNat,mul_one]
    apply max_le (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (half_scalar_bound (alpha ell:ℂ) hR) (by norm_num))
      (horizon_regularized_leading_phase_bound him) (norm_nonneg _) (by positivity)
  have hh := norm_add_le (correctedHCoordinates ell R s-horizonRegularizedLeadingTarget s)
    (horizonRegularizedLeadingTarget s)
  rw [sub_add_cancel] at hh
  exact hh.trans ((add_le_add he (horizon_regularized_leading_target_bound him)).trans_eq (by ring))

end RWZ.QNMFirstCorrection
