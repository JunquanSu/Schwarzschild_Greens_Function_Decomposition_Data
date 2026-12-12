import RWZ.ExteriorCriticalReturn
import RWZ.ContinuedUPSpace
import RWZ.PhysicalFrobeniusPropagationTransport
import RWZ.HorizonStateTransportEnergy
import RWZ.ExteriorMatchingEndpointModes

namespace RWZ.QNMActualRadial
open Real Complex Set Filter MeasureTheory Metric
open scoped Topology

/-- Collar row is u_X/(-s); the finite real propagator takes u_X itself. -/
noncomputable def seed (ell : ℕ) (a R B : ℝ) (s : ℂ) : RadialState :=
  ((ExteriorCollar.collarFamily .axial ell a R B 1 s).1,
   -s*(ExteriorCollar.collarFamily .axial ell a R B 1 s).2)

/-- SAME actual finite real propagator and actual returned collar seed. -/
noncomputable def state (ell : ℕ) (a R B : ℝ) (s : ℂ) (X : ℝ) : RadialState :=
  physicalRadialPropagator (physicalPotential .axial ell) s (1/R) X (seed ell a R B s)
noncomputable def normalizedState (ell : ℕ) (a R B : ℝ) (s : ℂ) (X : ℝ) : RadialState :=
  ((state ell a R B s X).1,(state ell a R B s X).2/s)
noncomputable def weightedState (ell : ℕ) (a R B : ℝ) (s : ℂ) (X : ℝ) : RadialState :=
  Complex.exp (s*(X:ℂ)) • normalizedState ell a R B s X

theorem actual_initial (ell : ℕ) (a R B : ℝ) (s : ℂ) :
    state ell a R B s (1/R)=seed ell a R B s := by
  exact congrArg (fun A : RadialState →L[ℂ] RadialState => A (seed ell a R B s))
    (physical_radial_propagator_initial (physicalPotential .axial ell) s (1/R))

theorem actual_state_derivative (ell : ℕ) (hell : 2≤ell)
    (a R B : ℝ) (s : ℂ) (X : ℝ) :
    HasDerivAt (state ell a R B s)
      ((state ell a R B s X).2,
       (s^2+(physicalPotential .axial ell X:ℂ))*(state ell a R B s X).1) X :=
  physical_radial_propagator_derivative (physical_potential_properties .axial ell hell).1 s (1/R) X _

theorem actual_seed_analytic (ell : ℕ) (hell : 2≤ell)
    {a R B : ℝ} (ha : 0<a) (hR : 8*(a+1)≤R) (hB : ExteriorCollar.farHeight<B) :
    AnalyticOnNhd ℂ (seed ell a R B) (closedBall (-(R:ℂ)) a) := by
  have hc := ExteriorCollar.collar_family_analytic .axial ell hell ha hR hB (Or.inl rfl)
  intro s hs
  have h1 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt
    (ExteriorCollar.collarFamily .axial ell a R B 1 s)).comp (hc s hs)
  have h2 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt
    (ExteriorCollar.collarFamily .axial ell a R B 1 s)).comp (hc s hs)
  exact h1.prod (analyticAt_id.neg.mul h2)

theorem actual_state_analytic (ell : ℕ) (hell : 2≤ell)
    {a R B : ℝ} (ha : 0<a) (hR : 8*(a+1)≤R) (hB : ExteriorCollar.farHeight<B) (X : ℝ) :
    AnalyticOnNhd ℂ (fun s => state ell a R B s X) (closedBall (-(R:ℂ)) a) := by
  have hP := physical_radial_propagator_entire (physical_potential_properties .axial ell hell).1 (1/R) X
  have hc := actual_seed_analytic ell hell ha hR hB
  intro s hs
  have he : AnalyticAt ℂ (fun z : (RadialState →L[ℂ] RadialState) × RadialState => z.1 z.2)
      (physicalRadialPropagator (physicalPotential .axial ell) s (1/R) X,seed ell a R B s) :=
    (ContinuousLinearMap.flip (ContinuousLinearMap.apply ℂ RadialState :
      RadialState →L[ℂ] (RadialState →L[ℂ] RadialState) →L[ℂ] RadialState)).analyticAt_bilinear _
  have hh : AnalyticAt ℂ (fun z : ℂ =>
      (physicalRadialPropagator (physicalPotential .axial ell) z (1/R) X,seed ell a R B z)) s :=
    (hP.analyticAt s).prod (hc s hs)
  exact he.comp_of_eq hh rfl

theorem actual_normalized_rows (ell : ℕ) (hell : 2≤ell) (a R B : ℝ)
    (s : ℂ) (hs : s≠0) (X : ℝ) :
    HasDerivAt (fun x => (normalizedState ell a R B s x).1)
      (s*(normalizedState ell a R B s X).2) X ∧
    HasDerivAt (fun x => (normalizedState ell a R B s x).2)
      (s*(normalizedState ell a R B s X).1+
        ((physicalPotential .axial ell X:ℂ)/s)*(normalizedState ell a R B s X).1) X :=
  horizon_lower_normalized_state_system hs
    (fun x => (actual_state_derivative ell hell a R B s x).fst)
    (fun x => (actual_state_derivative ell hell a R B s x).snd) X

end RWZ.QNMActualRadial
