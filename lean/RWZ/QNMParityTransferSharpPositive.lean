import RWZ.QNMParityTransferSharpAlgebra

namespace RWZ.QNMParityTransfer
open Real Complex Set Filter Metric MeasureTheory QNMActualHorizon
open scoped Topology
set_option maxHeartbeats 1200000

/-- Actual fixed-positive-observer wave direction, sharper than the
amplitude O(R^-1/2). Both actual value/derivative rows enter the estimate. -/
theorem actual_positive_horizon_slope (ell : ℕ) (hell : 2≤ell)
    {a X : ℝ} (ha : 0<a) (hX : 0<X) :
    ∃R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀R : ℝ,R0≤R →∀s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖(positiveWeighted ell hell R s X).1+(positiveWeighted ell hell R s X).2‖≤C/R := by
  obtain ⟨Rh,Cc,hRh,hCc,hb⟩ := actual_anchor_ready ell hell ha
  let E := horizonRegularizedLeadingTargetBound a+Cc
  let K := 2*Real.exp 2*E
  let Q := potentialMass (physicalPotential .axial ell)
  let M := sqrt 2*Real.exp (Q/2)*(Real.exp 2*K)
  let C := 4*M*Q+2*E/X
  have hE : 0<E := by
    dsimp [E,horizonRegularizedLeadingTargetBound,horizonRegularizedLeadingPhaseBound]
    positivity
  have hQ : 0≤Q := integral_nonneg (fun t=>abs_nonneg _)
  have hK : 0<K := by dsimp [K]; positivity
  have hM : 0<M := by dsimp [M]; positivity
  refine ⟨Rh,C,hRh,by dsimp [C]; positivity,?_⟩
  intro R hR s hs
  obtain ⟨hRj,hRg,hdata⟩ := hb R hR
  obtain ⟨_hcoef,hcnorm,hanchor⟩ := hdata s hs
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
  have hphase : ‖Complex.exp (s*(A:ℂ))‖≤Real.exp 2 := by
    convert (horizon_period_leading_anchor_phase ha.le hRo hs).1 using 1
    dsimp [A]
    congr 1
    push_cast
    ring
  have hseed : ‖Complex.exp (s*(A:ℂ)) • normalizedState ell hell R s A‖≤Real.exp 2*K := by
    rw [show A=-(1/R) from rfl,actual_initial ell hell R s hs0,norm_smul]
    exact mul_le_mul hphase hanchor (norm_nonneg _) (Real.exp_pos _).le
  have hcoeff : ‖horizonPeriodLeadingInverse s (A:ℂ) (u A,v A/s)‖≤E := by
    change ‖horizonPeriodLeadingInverse s (A:ℂ) (normalizedState ell hell R s A)‖≤E
    rw [actual_coordinate_dictionary ell hell R s hs0]
    exact hcnorm
  change ‖Complex.exp (s*(X:ℂ))*u X+Complex.exp (s*(X:ℂ))*(v X/s)‖≤C/R
  exact forward_wave_defect (physical_potential_properties .axial ell hell).1
    (physical_potential_properties .axial ell hell).2.1 hRp hX (by linarith) hs hs0 hsR hre
    (horizon_critical_outer_leg_disk ha.le hRo hs).2.1 hu hv
    (by dsimp [A]; have hp : 0<1/R := one_div_pos.mpr hRp; linarith) hcoeff hseed

end RWZ.QNMParityTransfer
