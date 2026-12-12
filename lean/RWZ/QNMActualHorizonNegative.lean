import RWZ.QNMActualHorizonPositive

namespace RWZ.QNMActualHorizon
open Real Complex Set Filter MeasureTheory Metric
open scoped Topology

/-- ACTUAL negative observer: reflect the real ODE AND derivative row.
The reflected free coefficients are swapped, without any frequency phase
reset. The factor 1-mu^-2 is never divided out. -/
theorem actual_negative_error (ell : ℕ) (hell : 2≤ell)
    {a X : ℝ} (ha : 0<a) (hX : X<0) :
    ∃ R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀ R : ℝ,R0≤R → ∀ s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖negativeWeighted ell hell R s X-(incomingTarget s,incomingTarget s)‖≤C/sqrt R := by
  obtain ⟨Rh,Cc,hRh,hCc,hb⟩ := actual_anchor_ready ell hell ha
  let E := horizonRegularizedLeadingTargetBound a+Cc
  let K := 2*Real.exp 2*E
  let V := physicalPotential .axial ell
  let Q := potentialMass V
  let M := sqrt 2*Real.exp (Q/2)*(Real.exp 2*K)
  let C := 2*M*Q+Cc+E/(-X)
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
  obtain ⟨hcoef,hcnorm,hanchor⟩ := hdata s hs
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
  have he := weighted_forward_free_error hVc hVi hs0 hsR hre hu hv (1/R) (-X) hAX
  rw [horizon_state_transport_reflected_mass] at he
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
  rw [hcoord] at he
  let c := horizonRegularizedLeadingCoordinates ell hell R s
  let cs : RadialState := (c.2,c.1)
  let ds : RadialState := ((horizonRegularizedLeadingTarget s).2,(horizonRegularizedLeadingTarget s).1)
  have hswapnorm : ‖cs‖≤E := by simpa only [cs,c,Prod.norm_def,max_comm] using hcnorm
  have hswaperror : ‖cs-ds‖≤Cc/sqrt R := by
    simpa only [cs,ds,c,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_comm] using hcoef
  have hphase : ‖Complex.exp (s*(((1/R:ℝ):ℂ)))‖≤Real.exp 2 := by
    convert (horizon_period_leading_anchor_phase ha.le hRo hs).2 using 1
    congr 1
    push_cast
    ring
  have hseed : ‖Complex.exp (s*(((1/R:ℝ):ℂ))) • (u (1/R),v (1/R)/s)‖≤Real.exp 2*K := by
    rw [hinitial,norm_smul,horizon_critical_transfer_J_norm]
    exact mul_le_mul hphase hanchor (norm_nonneg _) (Real.exp_pos _).le
  have hMact : sqrt 2*Real.exp (Q/2)*
      ‖Complex.exp (s*(((1/R:ℝ):ℂ))) • (u (1/R),v (1/R)/s)‖≤M :=
    mul_le_mul_of_nonneg_left hseed (by positivity)
  have hprop : ‖Complex.exp (s*((-X:ℝ):ℂ)) • (u (-X),v (-X)/s)-
      Complex.exp (s*((-X:ℝ):ℂ)) • (horizonPeriodLeadingFrame s ((-X:ℝ):ℂ) cs)‖≤(2*M*Q)/sqrt R := by
    apply he.trans
    calc
      _ ≤ M*Q/‖s‖ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hMact hQ) (norm_nonneg s)
      _ ≤ M*Q/(R/2) := div_le_div_of_nonneg_left (by positivity) (by positivity)
        ((horizon_critical_outer_leg_disk ha.le hRo hs).2.1)
      _ = (2*M*Q)*(1/R) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (QNMActualRadial.inverse_radius_sqrt hR1)
        (by positivity : 0≤2*M*Q)).trans_eq (by ring)
  have hframe := forward_frame_error hR1 hXm (show 2*a≤R by linarith) hs hswapnorm hswaperror
  change ‖Complex.exp (s*((-X:ℝ):ℂ)) • (horizonPeriodLeadingFrame s ((-X:ℝ):ℂ) cs)-
    (incomingTarget s,-incomingTarget s)‖≤(Cc+E/(-X))/sqrt R at hframe
  have hreflect : Complex.exp (s*((-X:ℝ):ℂ)) • (u (-X),v (-X)/s)=
      horizonCriticalTransferJ (negativeWeighted ell hell R s X) := by
    simp only [u,v,neg_neg,Complex.ofReal_neg,mul_neg,negativeWeighted,normalizedState,
      horizon_critical_transfer_J_apply,Prod.smul_mk,smul_eq_mul,neg_div]
    apply Prod.ext <;> dsimp only <;> ring
  have hnorm : ‖negativeWeighted ell hell R s X-(incomingTarget s,incomingTarget s)‖=
      ‖Complex.exp (s*((-X:ℝ):ℂ)) • (u (-X),v (-X)/s)-(incomingTarget s,-incomingTarget s)‖ := by
    rw [hreflect]
    rw [←horizon_critical_transfer_J_norm (negativeWeighted ell hell R s X-(incomingTarget s,incomingTarget s)),
      map_sub]
    simp only [horizon_critical_transfer_J_apply]
  rw [hnorm]
  calc
    _ ≤ ‖Complex.exp (s*((-X:ℝ):ℂ)) • (u (-X),v (-X)/s)-
      Complex.exp (s*((-X:ℝ):ℂ)) • (horizonPeriodLeadingFrame s ((-X:ℝ):ℂ) cs)‖+
      ‖Complex.exp (s*((-X:ℝ):ℂ)) • (horizonPeriodLeadingFrame s ((-X:ℝ):ℂ) cs)-
        (incomingTarget s,-incomingTarget s)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (2*M*Q)/sqrt R+(Cc+E/(-X))/sqrt R := add_le_add hprop hframe
    _ = C/sqrt R := by dsimp [C]; ring

end RWZ.QNMActualHorizon
