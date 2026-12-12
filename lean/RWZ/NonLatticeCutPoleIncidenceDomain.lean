import RWZ.NonLatticeCutPoleIncidenceLocal

namespace RWZ.NonLatticeCutPole.RealRate
open Set Filter Metric Complex ExteriorJost NonASStripIncidence
open scoped Topology

noncomputable def radialValue (L : ℝ) (β : ℝ) (upper : Bool) (X : ℂ) : ℂ :=
  Charts.value L β upper (horizonExteriorStateRho X)
noncomputable def radialFirst (L : ℝ) (β : ℝ) (upper : Bool) (X : ℂ) : ℂ :=
  Charts.first L β upper (horizonExteriorStateRho X)

theorem actual_radial_value_analytic (L : ℝ) (β : ℝ) (upper : Bool) :
    AnalyticOnNhd ℂ (radialValue L β upper) (halfStrip upper) := by
  intro X hX
  exact (Charts.value_analytic L β upper _ (actual_strip_rho_domain hX)).comp
    (horizon_exterior_state_rho_analytic X hX.1)

theorem actual_radial_first_analytic (L : ℝ) (β : ℝ) (upper : Bool) :
    AnalyticOnNhd ℂ (radialFirst L β upper) (halfStrip upper) := by
  intro X hX
  exact (Charts.first_analytic L β upper _ (actual_strip_rho_domain hX)).comp
    (horizon_exterior_state_rho_analytic X hX.1)

end RWZ.NonLatticeCutPole.RealRate
