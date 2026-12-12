import RWZ.HorizonPeriodLeadingRate

namespace RWZ
open Real Complex Set Filter
open scoped Topology

/-- The ACTUAL physical period expressed in anchor wave coefficients. -/
noncomputable def horizonPeriodLeadingActualWave (ell : ℕ) (R : ℝ) (s : ℂ) :=
  (horizonPeriodLeadingInverse s (-(1/(R:ℂ)))).comp
    ((horizonMonodromyOperator .axial ell (1/R) s).comp
      (horizonPeriodLeadingFrame s (-(1/(R:ℂ)))))

theorem horizon_period_leading_model_conjugate (s : ℂ) (R : ℝ) :
    (horizonPeriodLeadingInverse s (-(1/(R:ℂ)))).comp
      ((horizonPeriodLeadingPhysical s R).comp (horizonPeriodLeadingFrame s (-(1/(R:ℂ)))))=
      horizonPeriodLeadingWave s := by
  let X := -(1/(R:ℂ))
  have hi (v : RadialState) : horizonPeriodLeadingInverse s X (horizonPeriodLeadingFrame s X v)=v :=
    congrArg (fun P : RadialState →L[ℂ] RadialState => P v)
      (horizon_period_leading_inverse_left s X)
  apply ContinuousLinearMap.ext
  intro v
  simp only [horizonPeriodLeadingPhysical,ContinuousLinearMap.comp_apply]
  rw [hi,hi]

theorem horizon_period_leading_wave_difference (ell : ℕ) (R : ℝ) (s : ℂ) :
    horizonPeriodLeadingActualWave ell R s-horizonPeriodLeadingWave s=
      (horizonPeriodLeadingInverse s (-(1/(R:ℂ)))).comp
        ((horizonMonodromyOperator .axial ell (1/R) s-horizonPeriodLeadingPhysical s R).comp
          (horizonPeriodLeadingFrame s (-(1/(R:ℂ))))) := by
  rw [←horizon_period_leading_model_conjugate s R]
  apply ContinuousLinearMap.ext
  intro v
  simp only [horizonPeriodLeadingActualWave,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply,map_sub]

/-- Actual wave matrix with independently proved uniform conditioning.
Neither a model error nor a physical UP-bank selection is a premise. -/
theorem horizon_period_leading_actual_wave_error (ell : ℕ) (hell : 2≤ell)
    {a : ℝ} (ha : 0≤a) :
    ∃ R0 C : ℝ, 0<R0 ∧ 0<C ∧ ∀ R : ℝ, R0≤R → ∀ s : ℂ, ‖s+(R:ℂ)‖≤a →
      ‖horizonPeriodLeadingActualWave ell R s-horizonPeriodLeadingWave s‖≤C/sqrt R := by
  obtain ⟨Rp,C,hRp,hC,hb⟩ := horizon_period_leading_actual_operator_error ell hell ha
  refine ⟨max Rp (horizonCriticalOuterLegCutoff a),2*(Real.exp 2)^2*C,
    lt_of_lt_of_le hRp (le_max_left _ _),by positivity,?_⟩
  intro R hR s hs
  have hRp' : Rp≤R := (le_max_left _ _).trans hR
  have hRo : horizonCriticalOuterLegCutoff a≤R := (le_max_right _ _).trans hR
  obtain ⟨hF,hI⟩ := horizon_period_leading_anchor_conditioning ha hRo hs
  rw [horizon_period_leading_wave_difference]
  have hm := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hb R hRp' s hs) hF (norm_nonneg _) (by positivity : 0≤C/sqrt R))
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hI hm (norm_nonneg _) (Real.exp_pos _).le)).trans_eq (by ring)

end RWZ
