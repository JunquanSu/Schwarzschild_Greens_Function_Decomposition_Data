import RWZ.QNMSharpRadialOutgoingPairing

namespace RWZ.QNMSharpRadial
open Real Complex Set Filter Metric MeasureTheory GreenKernel
open scoped Topology
set_option maxHeartbeats 1200000

theorem positive_anchor_conditioning {a R : ℝ} {s : ℂ}
    (ha : 0≤a) (hR : horizonCriticalOuterLegCutoff a≤R) (hs : ‖s+(R:ℂ)‖≤a) :
    ‖horizonPeriodLeadingInverse s (((1/R:ℝ):ℂ))‖≤Real.exp 2 := by
  obtain ⟨hp,hm⟩ := horizon_period_leading_anchor_phase ha hR hs
  have h1 : ‖Complex.exp (s*(((1/R:ℝ):ℂ)))‖≤Real.exp 2 := by
    convert hm using 1; congr 1; push_cast; ring
  have h2 : ‖Complex.exp (-s*(((1/R:ℝ):ℂ)))‖≤Real.exp 2 := by
    convert hp using 1; congr 1; push_cast; ring
  exact (horizon_period_leading_frame_norm (Real.exp_pos _).le h1 h2).2

/-- Actual genuine UHP Down free coordinates (1,0)+O(1/R). -/
theorem down_coordinates_error (ell : ℕ) (hell : 2≤ell)
    {a R : ℝ} (ha : 0<a) (hR : PhysicalIncidenceProjector.threshold .axial ell a≤R)
    {s : ℂ} (hs : ‖s+(R:ℂ)‖≤a) :
    ‖horizonPeriodLeadingInverse s (((1/R:ℝ):ℂ))
       (PhysicalQNMExcitation.oppositeNormalized ell s (1/R))-((1,0):RadialState)‖≤
      (8*(Real.exp 2)^2*potentialMass (physicalPotential .axial ell))/R := by
  have hsb : s∈closedBall (-(R:ℂ)) a := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
  have hd := PhysicalIncidenceProjector.disk_domain .axial ell ha hR hsb
  have hRp : 0<R := hd.1
  have hRo : horizonCriticalOuterLegCutoff a≤R := by unfold horizonCriticalOuterLegCutoff; linarith [hd.2.1]
  let V := PhysicalQNMExcitation.oppositeNormalized ell s (1/R)
  let A : ℂ := ((1/R:ℝ):ℂ)
  let e := Complex.exp (s*A)
  have he : e≠0 := Complex.exp_ne_zero _
  have hQ : 0≤potentialMass (physicalPotential .axial ell) := integral_nonneg fun t=>abs_nonneg _
  have hu := PhysicalQNMExcitation.opposite_unit_errors ell hell hd.2.2.1 (by linarith [hd.2.2.2.2]) (1/R)
  have hun : ‖(V.1/e,V.2/e)-((1,1):RadialState)‖≤4*potentialMass (physicalPotential .axial ell)/‖s‖ := by
    rw [Prod.norm_def]; apply max_le
    · exact hu.1
    · simpa only [V,PhysicalQNMExcitation.oppositeNormalized,Prod.snd_sub,Prod.snd,div_div] using hu.2
  have hid : e • ((1,1):RadialState)=horizonPeriodLeadingFrame s A ((1,0):RadialState) := by
    rw [horizon_period_leading_frame_apply]
    simp only [Prod.smul_mk,smul_eq_mul,mul_one,mul_zero,add_zero,sub_zero,e]
  have hphase : ‖e‖≤Real.exp 2 := by
    dsimp [e,A]
    convert (horizon_period_leading_anchor_phase ha.le hRo hs).2 using 1; congr 1; push_cast; ring
  have hframe : ‖V-horizonPeriodLeadingFrame s A ((1,0):RadialState)‖≤
      Real.exp 2*(4*potentialMass (physicalPotential .axial ell)/‖s‖) := by
    rw [←hid,division_reconstruct e he V,norm_smul]
    exact mul_le_mul hphase hun (norm_nonneg _) (by positivity)
  have hi : horizonPeriodLeadingInverse s A V-((1,0):RadialState)=
      horizonPeriodLeadingInverse s A (V-horizonPeriodLeadingFrame s A ((1,0):RadialState)) := by
    rw [map_sub]
    have hh := congrArg (fun f : RadialState →L[ℂ] RadialState=>f ((1,0):RadialState)) (horizon_period_leading_inverse_left s A)
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using congrArg (fun w=>horizonPeriodLeadingInverse s A V-w) hh.symm
  rw [hi]
  calc
    _ ≤ ‖horizonPeriodLeadingInverse s A‖*‖V-horizonPeriodLeadingFrame s A ((1,0):RadialState)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ Real.exp 2*(Real.exp 2*(4*potentialMass (physicalPotential .axial ell)/‖s‖)) :=
      mul_le_mul (positive_anchor_conditioning ha.le hRo hs) hframe (norm_nonneg _) (by positivity)
    _ = (4*(Real.exp 2)^2*potentialMass (physicalPotential .axial ell))/‖s‖ := by ring
    _ ≤ (4*(Real.exp 2)^2*potentialMass (physicalPotential .axial ell))/(R/2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) ((horizon_critical_outer_leg_disk ha.le hRo hs).2.1)
    _ = _ := by ring

noncomputable def upCoordinates (ell : ℕ) (a R B : ℝ) (s : ℂ) : RadialState :=
  horizonPeriodLeadingInverse s (((1/R:ℝ):ℂ)) (QNMActualRadial.normalizedState ell a R B s (1/R))

theorem up_coordinates_dictionary (ell : ℕ) (a R B : ℝ) (s : ℂ) (hs0 : s≠0) :
    upCoordinates ell a R B s=(ExteriorCriticalReturn.incomingPlane ell a R B s,ExteriorCriticalReturn.outgoingPlane ell a R B s) := by
  simp only [upCoordinates,horizon_period_leading_inverse_apply,QNMActualRadial.normalizedState,
    QNMActualRadial.actual_initial,QNMActualRadial.seed,ExteriorCriticalReturn.incomingPlane,ExteriorCriticalReturn.outgoingPlane]
  apply Prod.ext <;> dsimp only <;> field_simp <;> ring

theorem actual_outgoing_coefficient_error (ell : ℕ) (hell : 2≤ell)
    {a R B E : ℝ} (ha : 0<a) (hR : PhysicalIncidenceProjector.threshold .axial ell a≤R)
    (hB : ExteriorCollar.farHeight<B) {s : ℂ} (hs : ‖s+(R:ℂ)‖≤a)
    (hc : ‖upCoordinates ell a R B s‖≤E) :
    ‖(upCoordinates ell a R B s).2-1‖≤
      (16*E*(Real.exp 2)^2*potentialMass (physicalPotential .axial ell))/R := by
  have hsb : s∈closedBall (-(R:ℂ)) a := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
  have hd := PhysicalIncidenceProjector.disk_domain .axial ell ha hR hsb
  have hp := actual_outgoing_normalized_pairing ell hell ha hd.2.1 hB hs (1/R)
  have hi := inverse_pairing s (((1/R:ℝ):ℂ)) (PhysicalQNMExcitation.oppositeNormalized ell s (1/R))
    (QNMActualRadial.normalizedState ell a R B s (1/R))
  rw [hp] at hi
  have hpair : horizonStateDet (horizonPeriodLeadingInverse s (((1/R:ℝ):ℂ)) (PhysicalQNMExcitation.oppositeNormalized ell s (1/R)))
      (upCoordinates ell a R B s)=1 := by
    change -2*horizonStateDet _ (upCoordinates ell a R B s)= -2 at hi
    linear_combination (-1/2:ℂ)*hi
  exact (outgoing_coefficient_error hc (down_coordinates_error ell hell ha hR hs) hpair).trans_eq (by ring)

end RWZ.QNMSharpRadial
