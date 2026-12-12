import RWZ.HorizonArcPhysical
import RWZ.HorizonLeftReflection

namespace RWZ
open Real Filter Set MeasureTheory intervalIntegral
open scoped Topology

theorem horizon_arc_physical_potential (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    (horizonArcExpansion p ell hell).V = physicalPotential p ell := by
  cases p <;> rfl

/-- Thin physical consumer of the disjoint HorizonLeftReflection proof.
All actual Taylor/analytic/integrability inputs are discharged here. This
is not presented as an independent second derivation of its reflected bound. -/
theorem horizon_arc_reflected_upper_absolute_vanishes (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) (hT : T < -(X+Y)) :
    Tendsto (fun j : ℕ => ∫ θ in (0:ℝ)..π,
      ‖horizonLeftReflectedDensity (horizonArcExpansion p ell hell) j T X Y θ‖) atTop (𝓝 0) := by
  have hVi : Integrable (horizonArcExpansion p ell hell).V := by
    rw [horizon_arc_physical_potential]
    exact (physical_potential_properties p ell hell).2.1
  exact (horizon_left_reflected_absolute_arc_vanishes (horizonArcExpansion p ell hell)
    (horizonArcPotentialSeries p ell) (horizon_arc_input_analytic p ell hell)
    (horizon_arc_input_coefficients p ell hell) hVi T X Y hT).2

theorem horizon_arc_reflected_upper_vanishes (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) (hT : T < -(X+Y)) :
    Tendsto (fun j : ℕ => ∫ θ in (0:ℝ)..π,
      horizonLeftReflectedDensity (horizonArcExpansion p ell hell) j T X Y θ) atTop (𝓝 0) := by
  have hVi : Integrable (horizonArcExpansion p ell hell).V := by
    rw [horizon_arc_physical_potential]
    exact (physical_potential_properties p ell hell).2.1
  exact horizon_left_reflected_arc_vanishes (horizonArcExpansion p ell hell)
    (horizonArcPotentialSeries p ell) (horizon_arc_input_analytic p ell hell)
    (horizon_arc_input_coefficients p ell hell) hVi T X Y hT

end RWZ
