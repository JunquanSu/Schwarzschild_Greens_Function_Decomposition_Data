import RWZ.HorizonRegularizedLeading
import RWZ.PhysicalIncidenceProjectorIncidence
import RWZ.QNMActualRadialForcing

namespace RWZ.QNMActualHorizon
open Real Complex Set Filter MeasureTheory Metric
open scoped Topology

/-- EXACT existing gap-free hatted physical state, no new horizon choice. -/
noncomputable def state (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ) (X : ℝ) : RadialState :=
  PhysicalIncidenceProjector.hatState .axial ell hell R X s
noncomputable def normalizedState (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ) (X : ℝ) : RadialState :=
  ((state ell hell R s X).1,(state ell hell R s X).2/s)
noncomputable def positiveWeighted (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ) (X : ℝ) : RadialState :=
  Complex.exp (s*(X:ℂ)) • normalizedState ell hell R s X
noncomputable def negativeWeighted (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ) (X : ℝ) : RadialState :=
  Complex.exp (-s*(X:ℂ)) • normalizedState ell hell R s X

noncomputable def incomingTarget (s : ℂ) : ℂ := 1-(horizonPeriodLeadingMu s)⁻¹^2
noncomputable def outgoingTarget (s : ℂ) : ℂ := 2*Complex.I*(horizonPeriodLeadingMu s)⁻¹

theorem actual_state_dictionary (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ) (X : ℝ) :
    state ell hell R s X=physicalRadialPropagator (physicalPotential .axial ell) s (-(1/R)) X
      ((PhysicalIncidenceProjector.hatAt .axial ell hell R s).1,
       s*(PhysicalIncidenceProjector.hatAt .axial ell hell R s).2) := rfl

theorem actual_initial (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ) (hs : s≠0) :
    normalizedState ell hell R s (-(1/R))=PhysicalIncidenceProjector.hatAt .axial ell hell R s := by
  simp only [normalizedState,actual_state_dictionary,physical_radial_propagator_initial,
    ContinuousLinearMap.id_apply]
  apply Prod.ext
  · rfl
  · dsimp only
    field_simp

theorem actual_rows (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ) (X : ℝ) :
    HasDerivAt (state ell hell R s)
      ((state ell hell R s X).2,
       (s^2+(physicalPotential .axial ell X:ℂ))*(state ell hell R s X).1) X :=
  PhysicalIncidenceProjector.hatState_hasDerivAt .axial ell hell R s X

theorem actual_coordinate_dictionary (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ) (hs : s≠0) :
    horizonPeriodLeadingInverse s (((-(1/R):ℝ):ℂ))
      (normalizedState ell hell R s (-(1/R)))=horizonRegularizedLeadingCoordinates ell hell R s := by
  rw [actual_initial ell hell R s hs]
  unfold horizonRegularizedLeadingCoordinates
  congr 1
  push_cast
  ring

theorem actual_anchor_reconstruct (ell : ℕ) (hell : 2≤ell) (R : ℝ) (s : ℂ) :
    PhysicalIncidenceProjector.hatAt .axial ell hell R s=
      horizonPeriodLeadingFrame s (-(1/(R:ℂ))) (horizonRegularizedLeadingCoordinates ell hell R s) := by
  exact (congrArg (fun P : RadialState →L[ℂ] RadialState => P (PhysicalIncidenceProjector.hatAt .axial ell hell R s))
    (horizon_period_leading_inverse_right s (-(1/(R:ℂ))))).symm

end RWZ.QNMActualHorizon
