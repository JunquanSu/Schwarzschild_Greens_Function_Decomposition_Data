import RWZ.HorizonRegularizedLeading

namespace RWZ
open Real Complex Set Filter MeasureTheory Metric
open scoped Topology

theorem horizon_regularized_leading_control_inverse_boundary :
    ‖((-1/2:ℂ))⁻¹‖=2 ∧ ‖((-1/2:ℂ))⁻¹+1‖=1 := by norm_num

theorem horizon_regularized_leading_control_inverse_factor_two :
    ¬ ‖((-1/2:ℂ))⁻¹+1‖≤‖(-1/2:ℂ)+1‖ := by norm_num

/-- A companion pair norm lower bound alone cannot exclude V2=0. -/
theorem horizon_regularized_leading_control_pair_norm_not_component :
    ∃ v : RadialState, 1≤‖v‖ ∧ v.2=0 := by
  exact ⟨(1,0),by norm_num [Prod.norm_def],rfl⟩

theorem horizon_regularized_leading_control_target_center :
    horizonRegularizedLeadingTarget 0=((0:ℂ),2*Complex.I) := by
  norm_num [horizonRegularizedLeadingTarget,horizonPeriodLeadingMu]

theorem horizon_regularized_leading_control_target_nonzero :
    horizonRegularizedLeadingTarget 0≠0 := by
  rw [horizon_regularized_leading_control_target_center]
  intro he
  have hi := congrArg (fun v : RadialState => v.2.im) he
  norm_num at hi

theorem horizon_regularized_leading_control_wrong_second_sign :
    horizonRegularizedLeadingTarget 0≠((0:ℂ),-2*Complex.I) := by
  rw [horizon_regularized_leading_control_target_center]
  intro he
  have hi := congrArg (fun v : RadialState => v.2.im) he
  norm_num at hi

theorem horizon_regularized_leading_control_actual_center (ell : ℕ) (hell : 2≤ell) :
    ∃ R0 C : ℝ, 0<R0 ∧ 0<C ∧ ∀ R : ℝ, R0≤R →
      ‖horizonRegularizedLeadingCoordinates ell hell R (-(R:ℂ))-
        horizonRegularizedLeadingTarget (-(R:ℂ))‖≤C/sqrt R := by
  obtain ⟨R0,C,hR0,hC,hb⟩ := horizon_regularized_leading_actual_error ell hell (a:=1) zero_lt_one
  exact ⟨R0,C,hR0,hC,fun R hR => hb R hR _ (by simp)⟩

theorem horizon_regularized_leading_control_physical_e1 (s : ℂ) (R : ℝ) :
    (horizonPeriodLeadingInverse s (-(1/(R:ℂ))) ((1,0):RadialState)).1=
      horizonRegularizedLeadingE s R/2 := by
  simp only [horizon_period_leading_inverse_apply,Prod.fst,add_zero,mul_one,
    horizon_regularized_leading_E_dictionary]

end RWZ
