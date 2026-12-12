import RWZ.QNMSharpRadialPairing

namespace RWZ.QNMSharpRadial
open Real Complex Set Filter Metric MeasureTheory GreenKernel
open scoped Topology

theorem companion_unit_errors_sharp (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {a R : ℝ} (ha : 0 < a) (hR : PhysicalIncidenceProjector.threshold p ell a ≤ R)
    {s : ℂ} (hs : s ∈ closedBall (-(R:ℂ)) a) :
    ‖(PhysicalIncidenceProjector.companion p ell hell (1/R) s).1/Complex.exp (s*((1/R:ℝ):ℂ))-1‖ ≤ 4*potentialMass (physicalPotential p ell)/‖s‖ ∧
    ‖(PhysicalIncidenceProjector.companion p ell hell (1/R) s).2/Complex.exp (s*((1/R:ℝ):ℂ))+1‖ ≤ 4*potentialMass (physicalPotential p ell)/‖s‖ := by
  have hd := PhysicalIncidenceProjector.disk_domain p ell ha hR hs
  have hm : 0 < (-s).re := by simpa using neg_pos.mpr hd.2.2.1
  have hQ0 : 0 ≤ potentialMass (physicalPotential p ell) := integral_nonneg fun x => abs_nonneg _
  have h4 : 4*potentialMass (horizonArcExpansion p ell hell).V ≤ ‖-s‖ := by
    rw [horizon_state_bounds_expansion_potential,norm_neg]
    linarith [hd.2.2.2.2]
  have hn : 0 < ‖s‖ := norm_pos_iff.mpr hd.2.2.2.1
  have hv := horizon_left_in_envelope_error (horizonArcExpansion p ell hell)
    (horizon_state_bounds_expansion_integrable p ell hell) hm h4 (-1/R)
  rw [←horizon_hatted_unit_value_eq] at hv
  have hp := horizon_hatted_unit_derivative_error (horizonArcExpansion p ell hell)
    (horizon_state_bounds_expansion_integrable p ell hell) hm h4 (-1/R)
  have hx : ((-1/R:ℝ):ℂ) = -((1/R:ℝ):ℂ) := by push_cast; ring
  have hex : (-s)*((-1/R:ℝ):ℂ) = s*((1/R:ℝ):ℂ) := by rw [hx]; ring
  rw [hex,norm_neg,horizon_state_bounds_expansion_potential] at hv hp
  constructor
  · simpa only [PhysicalIncidenceProjector.companion,horizonFloquetCanonicalState,neg_div] using hv.trans (by
      apply div_le_div_of_nonneg_right _ (norm_nonneg s)
      linarith [hQ0])
  · have he : (PhysicalIncidenceProjector.companion p ell hell (1/R) s).2/Complex.exp (s*((1/R:ℝ):ℂ))+1 =
        -(deriv (canonicalHorizon (horizonArcExpansion p ell hell) (-s)) (-1/R)/
          ((-s)*Complex.exp (s*((1/R:ℝ):ℂ)))-1) := by
      dsimp [PhysicalIncidenceProjector.companion,horizonFloquetCanonicalState]
      rw [show -(1/R:ℝ) = -1/R by ring]
      field_simp [hd.2.2.2.1,Complex.exp_ne_zero]
      ring
    rw [he,norm_neg]
    exact hp


end RWZ.QNMSharpRadial
