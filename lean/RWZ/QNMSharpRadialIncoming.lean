import RWZ.QNMSharpRadialAlgebra

namespace RWZ.QNMSharpRadial
open Real Complex Set Filter Metric MeasureTheory GreenKernel
open scoped Topology
set_option maxHeartbeats 1200000

/-- Genuine UHP companion has free coordinates (0,1)+O(1/R),
from BOTH actual unit rows, independent of any critical transfer. -/
theorem companion_coordinates_error (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {a R : ℝ} (ha : 0<a) (hR : PhysicalIncidenceProjector.threshold p ell a≤R)
    {s : ℂ} (hs : ‖s+(R:ℂ)‖≤a) :
    ‖horizonPeriodLeadingInverse s (-(1/(R:ℂ)))
       (PhysicalIncidenceProjector.companion p ell hell (1/R) s)-((0,1):RadialState)‖≤
      (8*(Real.exp 2)^2*potentialMass (physicalPotential p ell))/R := by
  have hsb : s∈closedBall (-(R:ℂ)) a := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
  have hd := PhysicalIncidenceProjector.disk_domain p ell ha hR hsb
  have hRp : 0<R := hd.1
  have hRo : horizonCriticalOuterLegCutoff a≤R := by unfold horizonCriticalOuterLegCutoff; linarith [hd.2.1]
  let V := PhysicalIncidenceProjector.companion p ell hell (1/R) s
  let A : ℂ := -(1/(R:ℂ))
  let e := Complex.exp (-s*A)
  have he : e≠0 := Complex.exp_ne_zero _
  have heq : e=Complex.exp (s*((1/R:ℝ):ℂ)) := by
    dsimp [e,A]; congr 1; push_cast; ring
  have hu := companion_unit_errors_sharp p ell hell ha hR hsb
  have hun : ‖(V.1/e,V.2/e)-((1,-1):RadialState)‖≤4*potentialMass (physicalPotential p ell)/‖s‖ := by
    rw [Prod.norm_def]; apply max_le
    · simpa only [V,heq,Prod.fst_sub,Prod.fst] using hu.1
    · simpa only [V,heq,Prod.snd_sub,Prod.snd,sub_neg_eq_add] using hu.2
  have hid : e • ((1,-1):RadialState)=horizonPeriodLeadingFrame s A ((0,1):RadialState) := by
    rw [horizon_period_leading_frame_apply]
    simp only [Prod.smul_mk,smul_eq_mul,mul_one,mul_neg,mul_zero,zero_add,zero_sub,e]
  have hframe : ‖V-horizonPeriodLeadingFrame s A ((0,1):RadialState)‖≤
      Real.exp 2*(4*potentialMass (physicalPotential p ell)/‖s‖) := by
    rw [←hid,division_reconstruct e he V,norm_smul]
    exact mul_le_mul (horizon_period_leading_anchor_phase ha.le hRo hs).2 hun (norm_nonneg _) (by positivity)
  have hi : horizonPeriodLeadingInverse s A V-((0,1):RadialState)=
      horizonPeriodLeadingInverse s A (V-horizonPeriodLeadingFrame s A ((0,1):RadialState)) := by
    rw [map_sub]
    have hh := congrArg (fun f : RadialState →L[ℂ] RadialState=>f ((0,1):RadialState)) (horizon_period_leading_inverse_left s A)
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using congrArg (fun w=>horizonPeriodLeadingInverse s A V-w) hh.symm
  rw [hi]
  calc
    _ ≤ ‖horizonPeriodLeadingInverse s A‖*‖V-horizonPeriodLeadingFrame s A ((0,1):RadialState)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ Real.exp 2*(Real.exp 2*(4*potentialMass (physicalPotential p ell)/‖s‖)) :=
      mul_le_mul (horizon_period_leading_anchor_conditioning ha.le hRo hs).2 hframe (norm_nonneg _) (by positivity)
    _ = (4*(Real.exp 2)^2*potentialMass (physicalPotential p ell))/‖s‖ := by ring
    _ ≤ (4*(Real.exp 2)^2*potentialMass (physicalPotential p ell))/(R/2) :=
      div_le_div_of_nonneg_left (by exact mul_nonneg (by positivity) (integral_nonneg fun x=>abs_nonneg _))
        (by positivity) ((horizon_critical_outer_leg_disk ha.le hRo hs).2.1)
    _ = _ := by ring

/-- Exact projector W fixes the actual incoming coefficient. The
coefficient premise is only a size bound, supplied by actual HRL below. -/
theorem actual_incoming_coefficient_error (ell : ℕ) (hell : 2≤ell)
    {a R E : ℝ} (ha : 0<a) (hR : PhysicalIncidenceProjector.threshold .axial ell a≤R)
    {s : ℂ} (hs : ‖s+(R:ℂ)‖≤a)
    (hc : ‖horizonRegularizedLeadingCoordinates ell hell R s‖≤E) :
    ‖(horizonRegularizedLeadingCoordinates ell hell R s).1-PhysicalIncidenceProjector.factor s‖≤
      (16*E*(Real.exp 2)^2*potentialMass (physicalPotential .axial ell))/R := by
  let A : ℂ := -(1/(R:ℂ))
  let H := PhysicalIncidenceProjector.hatAt .axial ell hell R s
  let V := PhysicalIncidenceProjector.companion .axial ell hell (1/R) s
  have hsb : s∈closedBall (-(R:ℂ)) a := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
  have hp := actual_horizon_pairing .axial ell hell ha hR hsb
  have hd := inverse_pairing s A H V
  have hcoord : horizonPeriodLeadingInverse s A H=horizonRegularizedLeadingCoordinates ell hell R s := rfl
  rw [hcoord] at hd
  have hpair : horizonStateDet (horizonRegularizedLeadingCoordinates ell hell R s)
      (horizonPeriodLeadingInverse s A V)=PhysicalIncidenceProjector.factor s := by
    change -2*horizonStateDet (horizonRegularizedLeadingCoordinates ell hell R s)
      (horizonPeriodLeadingInverse s A V)=horizonStateDet H V at hd
    change horizonStateDet H V= -2*PhysicalIncidenceProjector.factor s at hp
    rw [hp] at hd
    linear_combination (-1/2:ℂ)*hd
  exact (incoming_coefficient_error hc (companion_coordinates_error .axial ell hell ha hR hs) hpair).trans_eq (by ring)

end RWZ.QNMSharpRadial
