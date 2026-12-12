import RWZ.QNMFirstCorrectionHorizonCoordinates
import RWZ.HorizonRegularizedLeading

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def correctedHBound (ell : ℕ) (a : ℝ) : ℝ :=
  horizonRegularizedLeadingTargetBound a+2*‖(alpha ell:ℂ)‖*horizonRegularizedLeadingPhaseBound a

theorem corrected_H_bound_nonneg (ell : ℕ) (a : ℝ) : 0≤correctedHBound ell a := by
  dsimp [correctedHBound,horizonRegularizedLeadingTargetBound,horizonRegularizedLeadingPhaseBound]
  positivity

/-- Actual regularized horizon BOTH rows in global wave coefficients,
including the physical companion SECOND-row normalization. Its closeness
to a unit is derived, never an arbitrary state normalization premise. -/
theorem actual_horizon_coordinates_first (ell : ℕ) (hell : 2≤ell) {a : ℝ} (ha : 0<a) :
    ∃R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀R : ℝ,R0≤R →∀s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖horizonRegularizedLeadingCoordinates ell hell R s-correctedHCoordinates ell R s‖≤C/R := by
  obtain ⟨Rp,Cp,hRp,hCp,hP⟩ := actual_period_physical_first ell hell ha.le
  let F := horizonRegularizedLeadingPhaseBound a
  let H := correctedHBound ell a
  let Q := horizonRegularizedLeadingMass ell
  let C := 4*F*(Real.exp 2)^2*Cp+16*Q*H
  have hQ : 0≤Q := horizon_regularized_leading_mass_nonneg ell
  have hF : 0<F := Real.exp_pos _
  have hH : 0≤H := corrected_H_bound_nonneg ell a
  refine ⟨max Rp (max (PhysicalIncidenceProjector.threshold .axial ell a) 1),C,
    hRp.trans_le (le_max_left _ _),by dsimp [C];positivity,?_⟩
  intro R hR s hs
  have hRpR : Rp≤R := (le_max_left _ _).trans hR
  have hRj : PhysicalIncidenceProjector.threshold .axial ell a≤R :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hR1 : 1≤R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hRpos : 0<R := zero_lt_one.trans_le hR1
  have hsb : s∈closedBall (-(R:ℂ)) a := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
  have hd := PhysicalIncidenceProjector.disk_domain .axial ell ha hRj hsb
  have hRo : horizonCriticalOuterLegCutoff a≤R := by unfold horizonCriticalOuterLegCutoff;linarith [hd.2.1]
  have him := (horizon_critical_outer_leg_disk ha.le hRo hs).2.2.2
  obtain ⟨hV,_,_,hκ⟩ := horizon_regularized_leading_actual_inverse ell hell ha hRj hsb
  have hI := (horizon_period_leading_anchor_conditioning ha.le hRo hs).2
  have hpref := horizon_regularized_leading_prefactor_bound ell hell ha hRj hsb
  have htarget : ‖correctedHCoordinates ell R s‖≤H := corrected_horizon_target_bound ell hR1 him
  have hunit : ‖((1,0):RadialState)‖=1 := by norm_num [Prod.norm_def]
  have hPe : ‖(horizonMonodromyOperator .axial ell (1/R) s-horizonCorrectedPeriodPhysical ell R s) (1,0)‖≤Cp/R := by
    have hh := (ContinuousLinearMap.le_opNorm _ ((1,0):RadialState)).trans
      (mul_le_mul_of_nonneg_right (hP R hRpR s hs) (norm_nonneg _))
    simpa only [hunit,mul_one] using hh
  have hIe : ‖horizonPeriodLeadingInverse s (-(1/(R:ℂ)))
      ((horizonMonodromyOperator .axial ell (1/R) s-horizonCorrectedPeriodPhysical ell R s) (1,0))‖≤
      Real.exp 2*(Cp/R) := (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hI hPe (norm_nonneg _) (Real.exp_pos _).le)
  have hfirst : ‖horizonRegularizedLeadingPrefactor ell hell R s •
      (horizonPeriodLeadingInverse s (-(1/(R:ℂ)))
        ((horizonMonodromyOperator .axial ell (1/R) s-horizonCorrectedPeriodPhysical ell R s) (1,0)))‖≤
        (4*F*(Real.exp 2)^2*Cp)/R := by
    rw [_root_.norm_smul]
    exact (mul_le_mul hpref hIe (norm_nonneg _) (by positivity)).trans_eq (by dsimp [F];ring)
  have hsecond : ‖(horizonRegularizedLeadingRatio ell hell R s-1) • correctedHCoordinates ell R s‖≤(16*Q*H)/R := by
    rw [_root_.norm_smul]
    exact (mul_le_mul hκ htarget (norm_nonneg _) (by positivity)).trans_eq (by dsimp [Q];ring)
  rw [corrected_horizon_exact_error ell hell R s hV]
  exact (norm_add_le _ _).trans ((add_le_add hfirst hsecond).trans_eq (by dsimp [C];ring))

end RWZ.QNMFirstCorrection
