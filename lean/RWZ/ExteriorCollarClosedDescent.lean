import RWZ.ExteriorCollarBoundary
import RWZ.ExteriorCollarDescentPhysical

namespace RWZ.ExteriorCollar
open Set Filter MeasureTheory Complex
open scoped Topology

/-- Genuine physical bank value at closed damping, with explicit
nonvacuous strict-side approach fixing the frequency bank. -/
theorem descent_physical_closed_bank (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {h B eta sig T : ℝ} {s : ℂ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hB : farHeight < B) (heta : |eta| ≤ 1/4) (hsig : sig = 1 ∨ sig = -1)
    (hsd : s ∈ dampingDomain eta sig) (hs : s ≠ 0)
    (hd0 : 0 ≤ (ExteriorJost.damping s sig).re) (hT : 0 ≤ T) :
    descentState p ell h B eta sig s T = verticalState p ell h B sig s T := by
  have hr := far_closed_bank_overlap p ell hell hh hh1 hB heta hsig hsd hs hd0
  have hinit : farState p ell h B eta sig s = verticalState p ell h B sig s 0 := by
    apply Prod.ext
    · change farJost p ell h B eta sig s 0 = _
      rw [show farJost p ell h B eta sig s 0 = ExteriorJost.outgoingJost p ell h sig s B from hr.1]
      simp only [verticalState,descentPoint,Complex.ofReal_zero,mul_zero,sub_zero]
      rw [base_eq_vertical_point,ExteriorJost.spatial_jost_ray]
    · change farPrime p ell h B eta sig s 0/(-s) = _
      rw [show farPrime p ell h B eta sig s 0 = ExteriorJost.outgoingPrime p ell h sig s B from hr.2]
      simp only [verticalState,descentPoint,Complex.ofReal_zero,mul_zero,sub_zero]
      rw [base_eq_vertical_point]
      rw [(ExteriorJost.spatial_jost_derivative_ray p ell hell hh hsig hs hd0 B).deriv]
  have he := horizon_floquet_propagation_unique (descentK s sig)
    (descent_weight_continuous p ell hell hh B sig s)
    (fun t => (vertical_state_rows p ell hell hh B hsig hs hd0 t).1)
    (fun t => (vertical_state_rows p ell hell hh B hsig hs hd0 t).2) T hT
  simpa only [descentState,hinit,Prod.mk.eta] using he

end RWZ.ExteriorCollar
