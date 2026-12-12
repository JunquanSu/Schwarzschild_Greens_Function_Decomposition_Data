import RWZ.QNMParityTransferSharpPositive

namespace RWZ.QNMParityTransfer
open Real Complex Set Filter Metric MeasureTheory QNMActualHorizon
open scoped Topology
set_option maxHeartbeats 1200000

/-- Actual fixed-negative-observer wave direction, derived by reflection
of BOTH ODE rows. The potential is V(-t), with its actual equal mass. -/
theorem actual_negative_horizon_slope (ell : ℕ) (hell : 2≤ell)
    {a X : ℝ} (ha : 0<a) (hX : X<0) :
    ∃R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀R : ℝ,R0≤R →∀s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖(negativeWeighted ell hell R s X).1-(negativeWeighted ell hell R s X).2‖≤C/R := by
  obtain ⟨Rh,Cc,hRh,hCc,hb⟩ := actual_anchor_ready ell hell ha
  let E := horizonRegularizedLeadingTargetBound a+Cc
  let K := 2*Real.exp 2*E
  let V := physicalPotential .axial ell
  let Q := potentialMass V
  let M := sqrt 2*Real.exp (Q/2)*(Real.exp 2*K)
  let C := 4*M*Q+2*E/(-X)
  have hXm : 0< -X := neg_pos.mpr hX
  have hE : 0<E := by
    dsimp [E,horizonRegularizedLeadingTargetBound,horizonRegularizedLeadingPhaseBound]
    positivity
  have hQ : 0≤Q := integral_nonneg (fun t=>abs_nonneg _)
  have hK : 0<K := by dsimp [K]; positivity
  have hM : 0<M := by dsimp [M]; positivity
  refine ⟨max Rh (1/(-X)),C,lt_of_lt_of_le hRh (le_max_left _ _),by dsimp [C]; positivity,?_⟩
  intro R hR s hs
  obtain ⟨hRj,hRg,hdata⟩ := hb R ((le_max_left _ _).trans hR)
  obtain ⟨_hcoef,hcnorm,hanchor⟩ := hdata s hs
  have hRX : 1/(-X)≤R := (le_max_right _ _).trans hR
  have hR1 : 1≤R := by linarith
  have hRp : 0<R := by linarith
  have hRo : horizonCriticalOuterLegCutoff a≤R := by unfold horizonCriticalOuterLegCutoff; linarith
  have hs0 := (horizon_critical_outer_leg_disk ha.le hRo hs).2.2.1
  have hsR : 1≤‖s‖ := by
    have hsn := (horizon_critical_outer_leg_disk ha.le hRo hs).2.1
    linarith
  have hre : s.re≤0 := by
    have hh := QNMActualRadial.disk_real_negative (show 2*a≤R by linarith) hs
    linarith
  have hAX : 1/R≤-X := (div_le_iff₀ hRp).mpr (by
    have hh := (div_le_iff₀ hXm).mp hRX
    nlinarith)
  let u := fun t=>(state ell hell R s (-t)).1
  let v := fun t=>-(state ell hell R s (-t)).2
  have hu (t : ℝ) : HasDerivAt u (v t) t := by
    have hh : HasDerivAt (fun x=>(state ell hell R s x).1) (state ell hell R s (-t)).2 (-t) :=
      (actual_rows ell hell R s (-t)).fst
    simpa only [u,v,Function.comp_def,neg_smul,one_smul] using
      hh.scomp t ((hasDerivAt_id t).neg)
  have hv (t : ℝ) : HasDerivAt v ((s^2+(V (-t):ℂ))*u t) t := by
    have hh : HasDerivAt (fun x=>(state ell hell R s x).2)
        ((s^2+(V (-t):ℂ))*(state ell hell R s (-t)).1) (-t) := (actual_rows ell hell R s (-t)).snd
    simpa only [u,v,Function.comp_def,neg_smul,one_smul,neg_neg] using
      (hh.scomp t ((hasDerivAt_id t).neg)).neg
  have hVc : Continuous (fun t=>V (-t)) := (physical_potential_properties .axial ell hell).1.comp continuous_neg
  have hVi : Integrable (fun t=>V (-t)) := (physical_potential_properties .axial ell hell).2.1.comp_neg
  have hinitial : (u (1/R),v (1/R)/s)=
      horizonCriticalTransferJ (PhysicalIncidenceProjector.hatAt .axial ell hell R s) := by
    have hh := congrArg horizonCriticalTransferJ (actual_initial ell hell R s hs0)
    simpa only [u,v,normalizedState,horizon_critical_transfer_J_apply,neg_div] using hh
  have hcoord : horizonPeriodLeadingInverse s (((1/R:ℝ):ℂ)) (u (1/R),v (1/R)/s)=
      ((horizonRegularizedLeadingCoordinates ell hell R s).2,(horizonRegularizedLeadingCoordinates ell hell R s).1) := by
    rw [hinitial]
    unfold horizonRegularizedLeadingCoordinates
    rw [horizon_period_leading_inverse_apply,horizon_period_leading_inverse_apply,horizon_critical_transfer_J_apply]
    push_cast
    simp only [Prod.fst,Prod.snd,mul_neg,neg_mul,neg_neg,sub_neg_eq_add,sub_eq_add_neg]
  have hphase : ‖Complex.exp (s*(((1/R:ℝ):ℂ)))‖≤Real.exp 2 := by
    convert (horizon_period_leading_anchor_phase ha.le hRo hs).2 using 1
    congr 1
    push_cast
    ring
  have hseed : ‖Complex.exp (s*(((1/R:ℝ):ℂ))) • (u (1/R),v (1/R)/s)‖≤Real.exp 2*K := by
    rw [hinitial,norm_smul,horizon_critical_transfer_J_norm]
    exact mul_le_mul hphase hanchor (norm_nonneg _) (Real.exp_pos _).le
  have hcoeff : ‖horizonPeriodLeadingInverse s (((1/R:ℝ):ℂ)) (u (1/R),v (1/R)/s)‖≤E := by
    rw [hcoord]
    simpa only [Prod.norm_def,max_comm] using hcnorm
  have hh := forward_wave_defect hVc hVi hRp hXm (show 2*a≤R by linarith) hs hs0 hsR hre
    (horizon_critical_outer_leg_disk ha.le hRo hs).2.1 hu hv hAX hcoeff hseed
  rw [horizon_state_transport_reflected_mass] at hh
  simpa only [u,v,neg_neg,Complex.ofReal_neg,mul_neg,neg_mul,neg_div,sub_eq_add_neg,
    negativeWeighted,normalizedState,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] using hh

end RWZ.QNMParityTransfer
