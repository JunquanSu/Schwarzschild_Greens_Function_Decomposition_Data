import RWZ.Darboux
import RWZ.PhysicalHorizon

namespace RWZ
open Real MeasureTheory Filter
open scoped Topology

/-- Exact whole-line mass of the actual axial potential. -/
theorem physical_rw_integral {L : ℝ} (hL : 6 ≤ L) :
    (∫ X, physicalRW L X) = L-3/2 := by
  have hb := (exterior_z_horizon_limit.const_mul (-L)).add
    ((exterior_z_horizon_limit.pow 2).const_mul (3/2:ℝ))
  have ht := (exterior_z_infinity_limit.const_mul (-L)).add
    ((exterior_z_infinity_limit.pow 2).const_mul (3/2:ℝ))
  have h := integral_of_hasDerivAt_of_tendsto (physical_rw_primitive L)
    (physical_rw_integrable hL) hb ht
  norm_num at h
  linarith

theorem physical_rw_mass {L : ℝ} (hL : 6 ≤ L) :
    potentialMass (physicalRW L) = L-3/2 := by
  have he : (fun X => |physicalRW L X|) = physicalRW L := by
    funext X
    exact abs_of_pos (physical_rw_positive hL X)
  unfold potentialMass
  rw [he]
  exact physical_rw_integral hL

/-- The actual polar and axial integrals agree: their difference is the
integrable derivative of the physical superpotential, with equal endpoint
limits. No assumed equality of potential masses enters the proof. -/
theorem physical_zerilli_integral {L : ℝ} (hL : 6 ≤ L) :
    (∫ X, physicalZerilli ((L-2)/2) X) = L-3/2 := by
  have hlam : 2 ≤ (L-2)/2 := by linarith
  have hdiff (X : ℝ) : darbouxUX L (exteriorZ X) =
      (physicalZerilli ((L-2)/2) X-physicalRW L X)/2 := by
    have h := physical_darboux_factorization hL X
    rw [(physical_darboux_derivative hL X).deriv] at h
    linarith [h.1,h.2]
  have hid : Integrable (fun X => darbouxUX L (exteriorZ X)) := by
    have h := ((physical_zerilli_integrable hlam).sub (physical_rw_integrable hL)).div_const 2
    exact h.congr (Eventually.of_forall (fun X => (hdiff X).symm))
  have hi := integral_of_hasDerivAt_of_tendsto (physical_darboux_derivative hL) hid
    (physical_darboux_endpoint_limits hL).1 (physical_darboux_endpoint_limits hL).2
  have he : (fun X => darbouxUX L (exteriorZ X)) =
      (fun X => (physicalZerilli ((L-2)/2) X-physicalRW L X)/2) := funext hdiff
  rw [he,integral_div,integral_sub (physical_zerilli_integrable hlam) (physical_rw_integrable hL),
    physical_rw_integral hL] at hi
  linarith

theorem physical_zerilli_mass {L : ℝ} (hL : 6 ≤ L) :
    potentialMass (physicalZerilli ((L-2)/2)) = L-3/2 := by
  have hlam : 2 ≤ (L-2)/2 := by linarith
  have he : (fun X => |physicalZerilli ((L-2)/2) X|) =
      physicalZerilli ((L-2)/2) := by
    funext X
    exact abs_of_pos (zerilli_positive hlam (exterior_z_mem X).1 (exterior_z_mem X).2)
  unfold potentialMass
  rw [he]
  exact physical_zerilli_integral hL

/-- An explicit physical threshold replaces an unevaluated potential-mass
input in the complex horizon construction, for every gravitational mode. -/
theorem physical_potential_mass (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    potentialMass (physicalPotential p ell) = multipoleL ell-3/2 := by
  cases p with
  | axial => exact physical_rw_mass (multipole_L_bound ell hell)
  | polar => exact physical_zerilli_mass (multipole_L_bound ell hell)

end RWZ
