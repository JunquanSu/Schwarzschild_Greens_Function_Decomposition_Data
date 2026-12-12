import RWZ.OriginRadialLogAnalytic
import RWZ.OriginRadialLogFrequency

namespace RWZ.OriginRadialLog
open Complex

/-- A common coefficient vector continued on the two actual logarithmic
branches. The determinant records collinearity, not equality of the rows. -/
theorem actual_branch_determinant (L : ℝ) (ν : ℂ) {r : ℂ} (h0 : r≠0)
    (ha : originRegularSum L ν r≠0) (a b : ℂ) :
    RWZ.wronskian
      (a*originRegularPhysical L ν r+b*basisValue L ν (upperPrimitive L ν) r)
      (a*originRegularXState L ν r+b*basisFirst L ν (upperPrimitive L ν) r)
      (a*originRegularPhysical L ν r+b*basisValue L ν (lowerPrimitive L ν) r)
      (a*originRegularXState L ν r+b*basisFirst L ν (lowerPrimitive L ν) r)=
      -((2*(Real.pi:ℂ)*Complex.I)*miracleJet (regularizer L ν) 4)*b^2 := by
  have hv := actual_value_jump L ν r
  have hf := actual_first_jump L ν r
  have hw := actual_ordered_wronskian L ν (upperPrimitive L ν) h0 ha
  have hv' := eq_add_of_sub_eq hv
  have hf' := eq_add_of_sub_eq hf
  rw [hv',hf']
  calc
    _ = -((2*(Real.pi:ℂ)*Complex.I)*miracleJet (regularizer L ν) 4)*b^2*
        RWZ.wronskian (originRegularPhysical L ν r) (originRegularXState L ν r)
          (basisValue L ν (upperPrimitive L ν) r) (basisFirst L ν (upperPrimitive L ν) r) := by
      unfold RWZ.wronskian
      ring
    _ = _ := by rw [hw,mul_one]

/-- For every non-AS positive lattice frequency, the only local column whose
upper/lower logarithmic continuations are collinear is the regular column.
This theorem does not assume or conclude a global physical incidence match. -/
theorem actual_nonAS_regular_eigenline (ell : ℕ) (hell : 2≤ell) {N : ℕ}
    (hN : 0<N) (hAS : N≠removableASIndex ell) :
    ∃δ : ℝ,0<δ ∧ ∀r : ℂ,‖r‖ < δ → r ∈ Complex.slitPlane → ∀a b : ℂ,
      RWZ.wronskian
        (a*originRegularPhysical (multipoleL ell) ((N:ℂ)/2) r+
          b*basisValue (multipoleL ell) ((N:ℂ)/2) (upperPrimitive (multipoleL ell) ((N:ℂ)/2)) r)
        (a*originRegularXState (multipoleL ell) ((N:ℂ)/2) r+
          b*basisFirst (multipoleL ell) ((N:ℂ)/2) (upperPrimitive (multipoleL ell) ((N:ℂ)/2)) r)
        (a*originRegularPhysical (multipoleL ell) ((N:ℂ)/2) r+
          b*basisValue (multipoleL ell) ((N:ℂ)/2) (lowerPrimitive (multipoleL ell) ((N:ℂ)/2)) r)
        (a*originRegularXState (multipoleL ell) ((N:ℂ)/2) r+
          b*basisFirst (multipoleL ell) ((N:ℂ)/2) (lowerPrimitive (multipoleL ell) ((N:ℂ)/2)) r)=0 ↔ b=0 := by
  obtain ⟨δ,hδ,hlocal⟩ := actual_local_disk (multipoleL ell) ((N:ℂ)/2)
  have hc : (2*(Real.pi:ℂ)*Complex.I)*miracleJet (regularizer (multipoleL ell) ((N:ℂ)/2)) 4≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) (actual_nonAS_lattice_log_nonzero ell hell hN hAS)
  refine ⟨δ,hδ,fun r hr hs a b=>?_⟩
  rw [actual_branch_determinant _ _ (Complex.slitPlane_ne_zero hs) (hlocal r hr).2.1 a b]
  simp [hc]

end RWZ.OriginRadialLog
