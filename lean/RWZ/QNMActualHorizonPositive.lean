import RWZ.QNMActualHorizonBounds

namespace RWZ.QNMActualHorizon
open Real Complex Set Filter MeasureTheory Metric
open scoped Topology

/-- ACTUAL gap-free hatted horizon, positive observer. Whole disk, both
rows; no division by 1-mu^-2 and no horizon nonresonance or bank premise. -/
theorem actual_positive_error (ell : ℕ) (hell : 2≤ell)
    {a X : ℝ} (ha : 0<a) (hX : 0<X) :
    ∃ R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀ R : ℝ,R0≤R → ∀ s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖positiveWeighted ell hell R s X-(outgoingTarget s,-outgoingTarget s)‖≤C/sqrt R := by
  obtain ⟨Rh,Cc,hRh,hCc,hb⟩ := actual_anchor_ready ell hell ha
  let E := horizonRegularizedLeadingTargetBound a+Cc
  let K := 2*Real.exp 2*E
  let Q := potentialMass (physicalPotential .axial ell)
  let M := sqrt 2*Real.exp (Q/2)*(Real.exp 2*K)
  let C := 2*M*Q+Cc+E/X
  have hE : 0<E := by
    dsimp [E,horizonRegularizedLeadingTargetBound,horizonRegularizedLeadingPhaseBound]
    positivity
  have hQ : 0≤Q := integral_nonneg (fun t=>abs_nonneg _)
  have hK : 0<K := by dsimp [K]; positivity
  have hM : 0<M := by dsimp [M]; positivity
  refine ⟨Rh,C,hRh,by dsimp [C]; positivity,?_⟩
  intro R hR s hs
  obtain ⟨hRj,hRg,hdata⟩ := hb R hR
  obtain ⟨hcoef,hcnorm,hanchor⟩ := hdata s hs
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
  let A : ℝ := -(1/R)
  let u := fun t=>(state ell hell R s t).1
  let v := fun t=>(state ell hell R s t).2
  have hu (t : ℝ) : HasDerivAt u (v t) t := (actual_rows ell hell R s t).fst
  have hv (t : ℝ) : HasDerivAt v ((s^2+(physicalPotential .axial ell t:ℂ))*u t) t :=
    (actual_rows ell hell R s t).snd
  have he := weighted_forward_free_error (physical_potential_properties .axial ell hell).1
    (physical_potential_properties .axial ell hell).2.1 hs0 hsR hre hu hv A X
      (by dsimp [A]; have hh : 0<1/R := one_div_pos.mpr hRp; linarith)
  change ‖positiveWeighted ell hell R s X-
      Complex.exp (s*(X:ℂ)) • (horizonPeriodLeadingFrame s (X:ℂ)
        (horizonPeriodLeadingInverse s (A:ℂ) (normalizedState ell hell R s A)))‖≤
      (sqrt 2*Real.exp (Q/2)*‖Complex.exp (s*(A:ℂ)) • normalizedState ell hell R s A‖)*Q/‖s‖ at he
  rw [actual_coordinate_dictionary ell hell R s hs0] at he
  have hphase : ‖Complex.exp (s*(A:ℂ))‖≤Real.exp 2 := by
    convert (horizon_period_leading_anchor_phase ha.le hRo hs).1 using 1
    dsimp [A]
    congr 1
    push_cast
    ring
  have hseed : ‖Complex.exp (s*(A:ℂ)) • normalizedState ell hell R s A‖≤Real.exp 2*K := by
    rw [show A=-(1/R) from rfl,actual_initial ell hell R s hs0,norm_smul]
    exact mul_le_mul hphase hanchor (norm_nonneg _) (Real.exp_pos _).le
  have hMact : sqrt 2*Real.exp (Q/2)*‖Complex.exp (s*(A:ℂ)) • normalizedState ell hell R s A‖≤M :=
    mul_le_mul_of_nonneg_left hseed (by positivity)
  have hprop : ‖positiveWeighted ell hell R s X-
      Complex.exp (s*(X:ℂ)) • (horizonPeriodLeadingFrame s (X:ℂ)
        (horizonRegularizedLeadingCoordinates ell hell R s))‖≤(2*M*Q)/sqrt R := by
    apply he.trans
    calc
      _ ≤ M*Q/‖s‖ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hMact hQ) (norm_nonneg s)
      _ ≤ M*Q/(R/2) := div_le_div_of_nonneg_left (by positivity) (by positivity)
        ((horizon_critical_outer_leg_disk ha.le hRo hs).2.1)
      _ = (2*M*Q)*(1/R) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (QNMActualRadial.inverse_radius_sqrt hR1)
        (by positivity : 0≤2*M*Q)).trans_eq (by ring)
  have hframe := forward_frame_error hR1 hX (show 2*a≤R by linarith) hs hcnorm hcoef
  change ‖Complex.exp (s*(X:ℂ)) • (horizonPeriodLeadingFrame s (X:ℂ)
      (horizonRegularizedLeadingCoordinates ell hell R s))-(outgoingTarget s,-outgoingTarget s)‖≤(Cc+E/X)/sqrt R at hframe
  calc
    _ ≤ ‖positiveWeighted ell hell R s X-Complex.exp (s*(X:ℂ)) •
      (horizonPeriodLeadingFrame s (X:ℂ) (horizonRegularizedLeadingCoordinates ell hell R s))‖+
      ‖Complex.exp (s*(X:ℂ)) • (horizonPeriodLeadingFrame s (X:ℂ)
        (horizonRegularizedLeadingCoordinates ell hell R s))-(outgoingTarget s,-outgoingTarget s)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (2*M*Q)/sqrt R+(Cc+E/X)/sqrt R := add_le_add hprop hframe
    _ = C/sqrt R := by dsimp [C]; ring

end RWZ.QNMActualHorizon
