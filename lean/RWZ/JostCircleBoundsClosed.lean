import RWZ.HorizonStateTransport
import RWZ.GreenKernelClosedContinuationCanonical
import RWZ.ExteriorJostReal
import RWZ.ExteriorJostBounds

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

/-- SAME real Volterra flux, with no contraction or mass-smallness premise. -/
theorem jost_circle_bounds_closed_flux {V : ℝ → ℝ} (hi : Integrable V) (hc : Continuous V)
    (s : ℂ) (hre : 0 ≤ s.re) (hs : s ≠ 0) (X : ℝ) :
    ‖complexHorizonFlux V s X‖ ≤ Real.exp (potentialMass V/‖s‖)*potentialMass V := by
  have hW : Integrable (fun t => (V t:ℂ)) := Complex.ofRealCLM.integrable_comp hi
  have hC : Continuous (fun t => (V t:ℂ)) := Complex.continuous_ofReal.comp hc
  have hm : ExteriorJost.mass (fun t => (V t:ℂ)) = potentialMass V := by
    simp only [ExteriorJost.mass,potentialMass,Complex.norm_real,Real.norm_eq_abs]
  have hb := (ExteriorJost.flux_bound hre hs hW hC X).trans
    (mul_le_mul_of_nonneg_left (ExteriorJost.partial_le hW X) (Real.exp_pos _).le)
  simpa only [ExteriorJost.real_flux,hm] using hb

noncomputable def jostCircleHorizonUpperConstant (Q : ℝ) : ℝ := Real.exp Q*(1+Q)

/-- Actual closed-half-plane canonical normalized state, at every finite X.
The bound is proved from SAME Volterra and Locke's closed identity. -/
theorem jost_circle_bounds_closed_horizon (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (s : ℂ) (hre : 0 ≤ s.re) (hR : 1 ≤ ‖s‖) (X : ℝ) :
    ‖horizonFloquetCanonicalState p ell hell s s X‖ ≤
      jostCircleHorizonUpperConstant (potentialMass (physicalPotential p ell))*Real.exp (s.re*X) := by
  let V := physicalPotential p ell
  let Q := potentialMass V
  have hQ : 0 ≤ Q := integral_nonneg fun t => abs_nonneg _
  have hn : 0 < ‖s‖ := by linarith
  have hs : s ≠ 0 := norm_pos_iff.mp hn
  have hi := (physical_potential_properties p ell hell).2.1
  have hc := (physical_potential_properties p ell hell).1
  have he := GreenKernel.Volt.envelope_uniform_bound hre hs hi hc X
  have hf := jost_circle_bounds_closed_flux hi hc s hre hs X
  have hqr : Q/‖s‖ ≤ Q := (div_le_iff₀ hn).mpr (le_mul_of_one_le_right hQ hR)
  have hE : Real.exp (Q/‖s‖) ≤ Real.exp Q := Real.exp_le_exp.mpr hqr
  have hen : ‖complexHorizonEnvelope V s X‖ ≤ jostCircleHorizonUpperConstant Q := by
    apply he.trans
    exact hE.trans (le_mul_of_one_le_right (Real.exp_pos _).le (by linarith))
  have hgn : ‖complexHorizonEnvelope V s X+complexHorizonFlux V s X/s‖ ≤ jostCircleHorizonUpperConstant Q := by
    apply (norm_add_le _ _).trans
    rw [norm_div]
    calc
      _ ≤ Real.exp (Q/‖s‖)+(Real.exp (Q/‖s‖)*Q)/‖s‖ :=
        add_le_add he (div_le_div_of_nonneg_right hf hn.le)
      _ = Real.exp (Q/‖s‖)*(1+Q/‖s‖) := by ring
      _ ≤ Real.exp Q*(1+Q) := mul_le_mul hE (by linarith) (by positivity) (Real.exp_pos _).le
  have hd : deriv (complexHorizonIN V s) X/s = Complex.exp (s*(X:ℂ))*
      (complexHorizonEnvelope V s X+complexHorizonFlux V s X/s) := by
    rw [(GreenKernel.Volt.in_derivative hre hs hi hc X).deriv,complexHorizonINprime]
    field_simp [hs]
    <;> ring
  have hcanon : canonicalHorizon (horizonArcExpansion p ell hell) s = complexHorizonIN V s := by
    simpa only [V,horizon_state_bounds_expansion_potential] using
      GreenKernel.ClosedContinuation.canonical_closed_eq (horizonArcExpansion p ell hell)
        (horizon_state_bounds_expansion_integrable p ell hell) s hre hs
  change ‖(canonicalHorizon (horizonArcExpansion p ell hell) s X,
    deriv (canonicalHorizon (horizonArcExpansion p ell hell) s) X/s)‖ ≤ _
  rw [hcanon,hd,Prod.norm_def,complexHorizonIN,norm_mul,norm_mul]
  have hex : ‖Complex.exp (s*(X:ℂ))‖ = Real.exp (s.re*X) := by simp [Complex.norm_exp,Complex.mul_re]
  rw [hex]
  apply max_le
  · simpa only [mul_comm] using mul_le_mul_of_nonneg_left hen (Real.exp_pos _).le
  · simpa only [mul_comm] using mul_le_mul_of_nonneg_left hgn (Real.exp_pos _).le

theorem jost_circle_bounds_exponential_geometry (s : ℂ) (X : ℝ) :
    Real.exp (s.re*X) ≤ Real.exp (|s.re| * |X|) := by
  apply Real.exp_le_exp.mpr
  simpa only [abs_mul] using le_abs_self (s.re*X)

end RWZ
