import RWZ.ExteriorCollarFamily
import RWZ.ExteriorCriticalJostMass

namespace RWZ.ExteriorMatchingEndpoint
open Set Filter MeasureTheory Complex
open scoped Topology

/-- Actual ordered-series errors, including the derivative row. No
smallness or desired endpoint estimate is an input. -/
theorem ordered_unit_errors {W : ℝ → ℂ} {z : ℂ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hi : Integrable W) (hc : Continuous W) (x : ℝ) :
    ‖ExteriorJost.envelope W z x-1‖ ≤ Real.exp (ExteriorJost.mass W/‖z‖)*(ExteriorJost.mass W/‖z‖) ∧
    ‖ExteriorJost.envelope W z x+ExteriorJost.flux W z x/z-1‖ ≤
      2*Real.exp (ExteriorJost.mass W/‖z‖)*(ExteriorJost.mass W/‖z‖) := by
  have hf := ExteriorJost.envelope_error hz hz0 hi hc x
  have hp := ExteriorJost.partial_le hi x
  have hb : ‖ExteriorJost.envelope W z x-1‖ ≤
      Real.exp (ExteriorJost.mass W/‖z‖)*(ExteriorJost.mass W/‖z‖) := by
    exact hf.trans ((mul_le_mul_of_nonneg_left hp (by positivity :
      0 ≤ Real.exp (ExteriorJost.mass W/‖z‖)/‖z‖)).trans_eq (by ring))
  have hg : ‖ExteriorJost.flux W z x/z‖ ≤
      Real.exp (ExteriorJost.mass W/‖z‖)*(ExteriorJost.mass W/‖z‖) := by
    rw [norm_div]
    exact (div_le_div_of_nonneg_right ((ExteriorJost.flux_bound hz hz0 hi hc x).trans
      (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le)) (norm_nonneg _)).trans_eq (by ring)
  refine ⟨hb,?_⟩
  rw [show ExteriorJost.envelope W z x+ExteriorJost.flux W z x/z-1 =
    (ExteriorJost.envelope W z x-1)+ExteriorJost.flux W z x/z by ring]
  exact (norm_add_le _ _).trans ((add_le_add hb hg).trans_eq (by ring))

noncomputable def farUnitState (ell : ℕ) (h B eta : ℝ) (s : ℂ) : RadialState :=
  (ExteriorCollar.farJost .axial ell h B eta 1 s 0/Complex.exp (-s*ExteriorCollar.base h B 1),
   ExteriorCollar.farPrime .axial ell h B eta 1 s 0/(-s*Complex.exp (-s*ExteriorCollar.base h B 1)))

theorem far_unit_state_formula (ell : ℕ) (h B eta : ℝ) {s : ℂ} (hs : s ≠ 0) :
    farUnitState ell h B eta s =
      (ExteriorCollar.farEnvelope .axial ell h B eta 1 s 0,
       ExteriorCollar.farEnvelope .axial ell h B eta 1 s 0+
       ExteriorCollar.farFlux .axial ell h B eta 1 s 0/ExteriorCollar.damping s eta 1) := by
  have hx : ExteriorCollar.point h B eta 1 0 = ExteriorCollar.base h B 1 := by
    simp [ExteriorCollar.point,ExteriorCollar.base]
  apply Prod.ext
  · rw [farUnitState,ExteriorCollar.far_value_formula,hx]
    exact mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)
  · rw [farUnitState,ExteriorCollar.far_prime_formula _ _ _ _ _ _ _ _ hs (Or.inl rfl),hx]
    exact mul_div_cancel_left₀ _ (mul_ne_zero (neg_ne_zero.mpr hs) (Complex.exp_ne_zero _))

end RWZ.ExteriorMatchingEndpoint
