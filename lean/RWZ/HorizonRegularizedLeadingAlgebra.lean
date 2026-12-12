import RWZ.HorizonRegularizedLeadingBounds

namespace RWZ
open Real Complex Set Filter MeasureTheory Metric
open scoped Topology

/-- GLOBAL wave coefficients of the existing actual gap-free hatted state.
The e1 inside hatAt is still a PHYSICAL state vector. -/
noncomputable def horizonRegularizedLeadingCoordinates (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ) :
    RadialState :=
  horizonPeriodLeadingInverse s (-(1/(R:ℂ))) (PhysicalIncidenceProjector.hatAt .axial ell hell R s)

theorem horizon_regularized_leading_opposite_multiplier (s : ℂ) :
    horizonFloquetMultiplier (-s)=(horizonPeriodLeadingMu s)⁻¹ := by
  unfold horizonFloquetMultiplier horizonPeriodLeadingMu
  rw [←Complex.exp_neg]
  congr 1
  ring

theorem horizon_regularized_leading_coordinates_eq (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ) :
    horizonRegularizedLeadingCoordinates ell hell R s=
      horizonRegularizedLeadingPrefactor ell hell R s •
        (horizonPeriodLeadingInverse s (-(1/(R:ℂ)))
          (horizonMonodromyOperator .axial ell (1/R) s (1,0)-
            horizonFloquetMultiplier (-s) • ((1,0):RadialState))) := by
  simp only [horizonRegularizedLeadingCoordinates,PhysicalIncidenceProjector.hatAt,
    horizonRegularizedLeadingPrefactor,horizonRegularizedLeadingV2,
    horizon_period_leading_floquet_dictionary,map_smul]

/-- Exact model calculation retains the physical inverse frame applied to
e1. Its first wave coordinate is E/2, not1. -/
theorem horizon_regularized_leading_model_residual (s : ℂ) (R : ℝ) :
    horizonPeriodLeadingInverse s (-(1/(R:ℂ)))
      (horizonPeriodLeadingPhysical s R (1,0)-(horizonPeriodLeadingMu s)⁻¹ • ((1,0):RadialState))=
      (horizonRegularizedLeadingE s R/2) •
        (horizonPeriodLeadingMu s-(horizonPeriodLeadingMu s)⁻¹,2*Complex.I) := by
  let X := -(1/(R:ℂ))
  have hi (v : RadialState) : horizonPeriodLeadingInverse s X (horizonPeriodLeadingFrame s X v)=v :=
    congrArg (fun P : RadialState →L[ℂ] RadialState => P v)
      (horizon_period_leading_inverse_left s X)
  simp only [horizonPeriodLeadingPhysical,ContinuousLinearMap.comp_apply,map_sub,map_smul]
  rw [hi,horizon_period_leading_wave_apply]
  simp only [horizon_period_leading_inverse_apply,Prod.fst,Prod.snd,mul_one,mul_zero,
    add_zero,sub_zero,Prod.smul_mk,smul_eq_mul,Prod.fst_sub,Prod.snd_sub]
  rw [horizon_regularized_leading_E_dictionary]
  apply Prod.ext <;> (simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst,Prod.snd]; ring)

theorem horizon_regularized_leading_model_normalization
    (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ)
    (hV : horizonRegularizedLeadingV2 ell hell R s≠0) :
    horizonRegularizedLeadingPrefactor ell hell R s •
      (horizonPeriodLeadingInverse s (-(1/(R:ℂ)))
        (horizonPeriodLeadingPhysical s R (1,0)-(horizonPeriodLeadingMu s)⁻¹ • ((1,0):RadialState)))=
      horizonRegularizedLeadingRatio ell hell R s • horizonRegularizedLeadingTarget s := by
  have hμ := horizon_period_leading_mu_ne_zero s
  rw [horizon_regularized_leading_model_residual]
  simp only [horizonRegularizedLeadingPrefactor,horizonRegularizedLeadingRatio,
    horizonRegularizedLeadingTarget,Prod.smul_mk,smul_eq_mul]
  apply Prod.ext <;> dsimp only <;> field_simp [hμ,hV] <;> ring

/-- Actual period error and actual SECOND-row normalization error are
separated by an exact identity. No matching remainder is a premise. -/
theorem horizon_regularized_leading_exact_error
    (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ)
    (hV : horizonRegularizedLeadingV2 ell hell R s≠0) :
    horizonRegularizedLeadingCoordinates ell hell R s-horizonRegularizedLeadingTarget s=
      horizonRegularizedLeadingPrefactor ell hell R s •
        (horizonPeriodLeadingInverse s (-(1/(R:ℂ)))
          ((horizonMonodromyOperator .axial ell (1/R) s-horizonPeriodLeadingPhysical s R) (1,0)))+
      (horizonRegularizedLeadingRatio ell hell R s-1) • horizonRegularizedLeadingTarget s := by
  rw [horizon_regularized_leading_coordinates_eq,horizon_regularized_leading_opposite_multiplier]
  have he : horizonMonodromyOperator .axial ell (1/R) s (1,0)-
        (horizonPeriodLeadingMu s)⁻¹ • ((1,0):RadialState)=
      (horizonMonodromyOperator .axial ell (1/R) s-horizonPeriodLeadingPhysical s R) (1,0)+
        (horizonPeriodLeadingPhysical s R (1,0)-(horizonPeriodLeadingMu s)⁻¹ • ((1,0):RadialState)) := by
    simp only [ContinuousLinearMap.sub_apply]
    abel
  rw [he,map_add,smul_add,horizon_regularized_leading_model_normalization ell hell R s hV,
    sub_smul,one_smul]
  abel

end RWZ
