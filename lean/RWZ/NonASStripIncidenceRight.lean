import RWZ.NonASStripIncidenceDomain

namespace RWZ.NonASStripIncidence
open Set Filter Metric Complex ExteriorJost
open scoped Topology

/-- The tested actual Delta-zero condition eliminates the actual reflected
column. No desired state equality is supplied as a matching hypothesis. -/
theorem actual_right_match_of_Delta_zero (ell : ℕ) (hell : 2≤ell) {N : ℕ} (hN : 0<N)
    (upper : Bool) (hD : HorizonCutCancellation.reducedW .axial ell hell (NegativeRadialCharts.sign upper) N=0)
    {X : ℂ} (hX : X∈halfStrip upper) (hr : 0<X.re) :
    horizonExteriorBridgeState .axial ell hell (nu N) X=
      coefficient ell hell N upper •
        (radialValue (multipoleL ell) N upper X,radialFirst (multipoleL ell) N upper X) := by
  have hs := RightJost.opposite_direction (NegativeRadialCharts.sign_cases upper)
  have hd : 0≤(damping (nu N) (-NegativeRadialCharts.sign upper)).re := by
    simp [nu,damping,speed,Complex.mul_re,Complex.div_re]
  have hb := horizon_exterior_bridge_matches_right .axial ell hell hs (nu_nonzero hN) hd
    (show X∈horizonExteriorBridgeRightDomain from ⟨hX.1,hr⟩)
  have hu := NegativeRadialCharts.actual_UP_quadrant_rows ell hell hN upper X
    (show X∈NegativeRadialCharts.quadrant upper from ⟨hr,hX.2⟩)
  have hfreq : NegativeRadialBank.frequency N= -nu N := rfl
  rw [hfreq] at hu
  unfold NegativeRadialCharts.pullbackValue NegativeRadialCharts.pullbackFirst at hu
  rw [←actual_right_rho_dictionary hr] at hu
  have hRef := actual_reflection_zero_of_Delta_zero ell hell N (NegativeRadialCharts.sign upper) hD
  unfold horizonExteriorStateRightH horizonExteriorStateRightFirst at hb
  rw [hRef] at hb
  simp only [zero_mul,add_zero,neg_neg] at hb
  rw [hu.1,hu.2] at hb
  refine hb.trans ?_
  simp only [coefficient,radialValue,radialFirst,Prod.smul_mk,smul_eq_mul]
  apply Prod.ext <;> dsimp <;> ring

end RWZ.NonASStripIncidence
