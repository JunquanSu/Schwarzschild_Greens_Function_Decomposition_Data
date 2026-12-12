import RWZ.HorizonRegularizedLeadingAlgebra

namespace RWZ
open Real Complex Set Filter MeasureTheory Metric
open scoped Topology

/-- The actual existing hatted horizon, in GLOBAL wave coefficients at
the fixed anchor. Actual period and companion errors are eliminated;
there is no desired matching, gap, nonresonance or UP-bank premise. -/
theorem horizon_regularized_leading_actual_error (ell : ℕ) (hell : 2≤ell)
    {a : ℝ} (ha : 0<a) :
    ∃ R0 C : ℝ, 0<R0 ∧ 0<C ∧ ∀ R : ℝ, R0≤R → ∀ s : ℂ, ‖s+(R:ℂ)‖≤a →
      ‖horizonRegularizedLeadingCoordinates ell hell R s-horizonRegularizedLeadingTarget s‖≤C/sqrt R := by
  obtain ⟨Rp,Cp,hRp,hCp,hP⟩ := horizon_period_leading_actual_operator_error ell hell ha.le
  let F := horizonRegularizedLeadingPhaseBound a
  let H := horizonRegularizedLeadingTargetBound a
  let Q := horizonRegularizedLeadingMass ell
  let C := 4*F*(Real.exp 2)^2*Cp+16*Q*H
  let R0 := max Rp (max (PhysicalIncidenceProjector.threshold .axial ell a) 1)
  have hQ : 0≤Q := horizon_regularized_leading_mass_nonneg ell
  have hF : 0<F := Real.exp_pos _
  have hH : 0≤H := by dsimp [H,horizonRegularizedLeadingTargetBound]; positivity
  refine ⟨R0,C,lt_of_lt_of_le hRp (le_max_left _ _),by dsimp [C]; positivity,?_⟩
  intro R hR s hs
  have hRp' : Rp≤R := (le_max_left _ _).trans hR
  have hRj : PhysicalIncidenceProjector.threshold .axial ell a≤R :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hR1 : 1≤R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hRp0 : 0<R := by linarith
  have hsb : s∈closedBall (-(R:ℂ)) a := by
    simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
  have hd := PhysicalIncidenceProjector.disk_domain .axial ell ha hRj hsb
  have hRo : horizonCriticalOuterLegCutoff a≤R := by
    unfold horizonCriticalOuterLegCutoff
    linarith [hd.2.1]
  have him := (horizon_critical_outer_leg_disk ha.le hRo hs).2.2.2
  obtain ⟨hV,_,_,hκ⟩ := horizon_regularized_leading_actual_inverse ell hell ha hRj hsb
  have hI := (horizon_period_leading_anchor_conditioning ha.le hRo hs).2
  have hpref := horizon_regularized_leading_prefactor_bound ell hell ha hRj hsb
  have htarget := horizon_regularized_leading_target_bound him
  have hunit : ‖((1,0):RadialState)‖=1 := by norm_num [Prod.norm_def]
  have hPe : ‖(horizonMonodromyOperator .axial ell (1/R) s-horizonPeriodLeadingPhysical s R) (1,0)‖≤Cp/sqrt R := by
    have hh := (ContinuousLinearMap.le_opNorm _ ((1,0):RadialState)).trans
      (mul_le_mul_of_nonneg_right (hP R hRp' s hs) (norm_nonneg _))
    simpa only [hunit,mul_one] using hh
  have hIe : ‖horizonPeriodLeadingInverse s (-(1/(R:ℂ)))
      ((horizonMonodromyOperator .axial ell (1/R) s-horizonPeriodLeadingPhysical s R) (1,0))‖≤
      Real.exp 2*(Cp/sqrt R) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hI hPe (norm_nonneg _) (Real.exp_pos _).le)
  have hfirst : ‖horizonRegularizedLeadingPrefactor ell hell R s •
      (horizonPeriodLeadingInverse s (-(1/(R:ℂ)))
        ((horizonMonodromyOperator .axial ell (1/R) s-horizonPeriodLeadingPhysical s R) (1,0)))‖≤
      (4*F*(Real.exp 2)^2*Cp)/sqrt R := by
    rw [norm_smul]
    exact (mul_le_mul hpref hIe (norm_nonneg _) (by positivity)).trans_eq (by dsimp [F]; ring)
  have hsqrt : 0<sqrt R := sqrt_pos.mpr hRp0
  have hsqrt1 : 1≤sqrt R := by simpa using sqrt_le_sqrt hR1
  have hsqrtR : sqrt R≤R := by nlinarith [sq_sqrt hRp0.le]
  have hκ' : ‖horizonRegularizedLeadingRatio ell hell R s-1‖≤16*Q/sqrt R :=
    hκ.trans (div_le_div_of_nonneg_left (by positivity) hsqrt hsqrtR)
  have hsecond : ‖(horizonRegularizedLeadingRatio ell hell R s-1) • horizonRegularizedLeadingTarget s‖≤
      (16*Q*H)/sqrt R := by
    rw [norm_smul]
    exact (mul_le_mul hκ' htarget (norm_nonneg _) (by positivity)).trans_eq (by dsimp [H]; ring)
  rw [horizon_regularized_leading_exact_error ell hell R s hV]
  exact ((norm_add_le _ _).trans (add_le_add hfirst hsecond)).trans_eq (by dsimp [C]; ring)

end RWZ
