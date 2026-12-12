import RWZ.NonLatticeCutPoleIncidenceDomain
namespace RWZ.NonLatticeCutPole.RealRate
open Set Filter Metric Complex ExteriorJost NonASStripIncidence
open scoped Topology

theorem actual_right_match_of_W_zero (ell : ℕ) (hell : 2≤ell) {β : ℝ} (hβ : 0<β)
    (upper : Bool) (hW : ContinuedUP.fullW .axial ell hell (NegativeRadialCharts.sign upper) (freq β)=0)
    {X : ℂ} (hX : X∈halfStrip upper) (hr : 0<X.re) :
    horizonExteriorBridgeState .axial ell hell (freq β) X=
      coefficient ell hell β upper •
        (radialValue (multipoleL ell) β upper X,radialFirst (multipoleL ell) β upper X) := by
  have hd := Bank.frequency_damping β (NegativeRadialCharts.sign upper)
  have hb := horizon_exterior_bridge_matches_right .axial ell hell (NegativeRadialCharts.sign_cases upper)
    (freq_nonzero hβ) hd (show X∈horizonExteriorBridgeRightDomain from ⟨hX.1,hr⟩)
  have hu := Charts.actual_UP_quadrant_rows ell hell hβ upper X
    (show X∈NegativeRadialCharts.quadrant upper from ⟨hr,hX.2⟩)
  rw [bank_frequency_dictionary] at hu
  unfold Charts.pullbackValue Charts.pullbackFirst at hu
  rw [←actual_right_rho_dictionary hr] at hu
  have hinc := (PhysicalIncidence.Ainc_zero_iff_fullW_zero .axial ell hell
    (NegativeRadialCharts.sign upper) (freq_nonzero hβ)).mpr hW
  unfold horizonExteriorStateRightH horizonExteriorStateRightFirst at hb
  rw [hinc] at hb
  simp only [zero_mul,zero_add] at hb
  rw [hu.1,hu.2] at hb
  refine hb.trans ?_
  simp only [coefficient,radialValue,radialFirst,Prod.smul_mk,smul_eq_mul]
  apply Prod.ext <;> dsimp <;> ring
end RWZ.NonLatticeCutPole.RealRate
