import RWZ.NonASStripIncidenceRight
import RWZ.HorizonRadialCompanion

namespace RWZ.NonASStripIncidence
open Set Filter Metric Complex ExteriorJost
open scoped Topology

/-- A tested actual Delta-zero condition gives BOTH-row equality on the
WHOLE chosen half-strip, using the already constructed actual strip state.
No desired matching equality is an input. The Delta test is eliminated
only by the later non-AS contradiction, not by this intermediate theorem. -/
theorem actual_half_strip_match_of_Delta_zero (ell : ℕ) (hell : 2≤ell) {N : ℕ} (hN : 0<N)
    (upper : Bool) (hD : HorizonCutCancellation.reducedW .axial ell hell (NegativeRadialCharts.sign upper) N=0) :
    EqOn (horizonExteriorBridgeState .axial ell hell (nu N))
      (fun X=>coefficient ell hell N upper •
        (radialValue (multipoleL ell) N upper X,radialFirst (multipoleL ell) N upper X)) (halfStrip upper) := by
  have hf := (horizon_exterior_bridge_state_analytic .axial ell hell (nu N)).mono
    (show halfStrip upper⊆horizonExteriorStateStrip from inter_subset_left)
  have hg : AnalyticOnNhd ℂ (fun X=>coefficient ell hell N upper •
      (radialValue (multipoleL ell) N upper X,radialFirst (multipoleL ell) N upper X)) (halfStrip upper) := by
    intro X hX
    have hc : AnalyticAt ℂ (fun _ : ℂ=>coefficient ell hell N upper) X := analyticAt_const
    exact hc.smul ((actual_radial_value_analytic (multipoleL ell) N upper X hX).prod
      (actual_radial_first_analytic (multipoleL ell) N upper X hX))
  apply hf.eqOn_of_preconnected_of_eventuallyEq hg (half_strip_convex upper).isPreconnected (test_point_mem upper)
  have ho : IsOpen ((halfStrip upper)∩{X : ℂ | 0<X.re}) :=
    (half_strip_open upper).inter (isOpen_lt continuous_const Complex.continuous_re)
  filter_upwards [ho.mem_nhds (show testPoint upper∈(halfStrip upper)∩{X : ℂ | 0<X.re} from
    ⟨test_point_mem upper,test_point_right upper⟩)] with X hX
  exact actual_right_match_of_Delta_zero ell hell hN upper hD hX.1 hX.2

/-- Literal actual left Frobenius rows versus the SAME actual UP radial
chart, with the nonzero matching coefficient derived above. -/
theorem actual_left_rows_of_Delta_zero (ell : ℕ) (hell : 2≤ell) {N : ℕ} (hN : 0<N)
    (upper : Bool) (hD : HorizonCutCancellation.reducedW .axial ell hell (NegativeRadialCharts.sign upper) N=0)
    {X : ℂ} (hX : X∈halfStrip upper) (hl : X.re<0) :
    coefficient ell hell N upper*NegativeRadialCharts.value (multipoleL ell) N upper
        (physicalComplexRho (-Complex.exp X))=physicalFrobeniusHorizon (physicalRWCoeff (multipoleL ell)) (nu N) X ∧
    coefficient ell hell N upper*NegativeRadialCharts.first (multipoleL ell) N upper
        (physicalComplexRho (-Complex.exp X))=physicalFrobeniusHorizonState (physicalRWCoeff (multipoleL ell)) (nu N) X := by
  have he := actual_half_strip_match_of_Delta_zero ell hell hN upper hD hX
  have hh := horizon_exterior_bridge_matches_left .axial ell hell (nu N)
    (HorizonRadialCompanion.positive_lattice_nonresonant hN)
      (show X∈horizonExteriorBridgeLeftDomain from ⟨hX.1,hl⟩)
  have hc := he.symm.trans hh
  constructor
  · simpa only [Prod.smul_mk,smul_eq_mul,radialValue,horizon_exterior_state_rho_left hl,
      horizonExteriorStateLeftH] using congrArg Prod.fst hc
  · simpa only [Prod.smul_mk,smul_eq_mul,radialFirst,horizon_exterior_state_rho_left hl,
      horizonExteriorStateLeftFirst] using congrArg Prod.snd hc

end RWZ.NonASStripIncidence
