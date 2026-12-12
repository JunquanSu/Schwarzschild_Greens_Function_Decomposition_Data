import RWZ.SpecialFrequencyStrengthDerivativeNormalization

namespace RWZ
open Set Filter Polynomial
open scoped Topology
set_option maxHeartbeats 1600000

/-- Correct density for the ACTUAL frozen P9, with dX=r/(r-1)dr.
This definition is not a claim about a contour or its winding numbers. -/
noncomputable def strengthDerivativeDensity (r : ℂ) : ℂ :=
  Complex.exp (8*r)*(coNumerator.eval r)^2/(r*(r-1)^9)

/-- Actual squared UP times the exact radial Jacobian. The missing
eight powers in the proposed simple-pole density cannot be discarded. -/
theorem strength_derivative_actual_density (X : ℝ) :
    (coRealU X)^2*((exteriorRho X:ℂ)/((exteriorRho X:ℂ)-1)) =
      strengthDerivativeDensity (exteriorRho X:ℂ) := by
  let r : ℂ := exteriorRho X
  have hr : r≠0 := Complex.ofReal_ne_zero.mpr (by have := exterior_rho_gt_one X; linarith)
  have h1 : r-1≠0 := by
    have hh : exteriorRho X-1≠0 := by have := exterior_rho_gt_one X; linarith
    change (exteriorRho X:ℂ)-1≠0
    exact_mod_cast hh
  have he : Complex.exp (4*(X:ℂ))^2=Complex.exp (8*r)*(r-1)^8 := by
    have hh := congrArg (fun y:ℝ => (y:ℂ)) (co_real_exp_identity X)
    simpa [Complex.ofReal_exp,r] using hh
  unfold coRealU strengthDerivativeDensity
  rw [co_numerator_identity r hr h1]
  change (Complex.exp (4*(X:ℂ))*(coNumerator.eval r/(r*(r-1)^8)))^2*(r/(r-1)) =
    Complex.exp (8*r)*(coNumerator.eval r)^2/(r*(r-1)^9)
  rw [mul_pow,he]
  field_simp [hr,h1]
  <;> ring

theorem strength_derivative_P9_at_zero : coNumerator.eval 0 = (-1164765:ℂ)/524288 := by
  norm_num [coNumerator]

theorem strength_derivative_P9_at_one : coNumerator.eval 1 = (-945:ℂ)/524288 := by
  norm_num [coNumerator]

theorem strength_derivative_P9_no_horizon_cancellation : coNumerator.eval 1 ≠ 0 := by
  rw [strength_derivative_P9_at_one]; norm_num

/-- The actual physical jet Wronskian, ready for a future proved contour
calculation. It is NOT evaluated here by assuming the residue formula. -/
theorem strength_derivative_actual_jet_W {X : ℝ} (hX : 0<X) :
    wronskian (coRealU X) (coRealPrime X)
      ((strengthDerivativeJet 1 X).1-(strengthDerivativeJet (-1) X).1)
      ((strengthDerivativeJet 1 X).2-(strengthDerivativeJet (-1) X).2) =
      8*Complex.I*(strengthDerivativeActual:ℂ) := by
  have hδ := strength_derivative_bank_xi hX
  have h0 := congrArg Prod.fst hδ
  have h1 := congrArg Prod.snd hδ
  change (strengthDerivativeJet 1 X).1-(strengthDerivativeJet (-1) X).1 =
    (-Complex.I*(strengthDerivativeActual:ℂ)/4)*(specialXi 6 X:ℂ) at h0
  change (strengthDerivativeJet 1 X).2-(strengthDerivativeJet (-1) X).2 =
    (-Complex.I*(strengthDerivativeActual:ℂ)/4)*((deriv (specialXi 6) X:ℝ):ℂ) at h1
  rw [wronskian,h0,h1]
  have hw := co_xi_wronskian X
  linear_combination Complex.I*(strengthDerivativeActual:ℂ)/4*hw

/-- Pure variation-of-parameters calculus. The inhomogeneous state rows
are explicit inputs in this generic lemma; they are not silently asserted
for the physical frequency jet, nor is any endpoint integral inferred. -/
theorem strength_derivative_variation_identity {v vp : ℝ → ℂ} {X : ℝ}
    (hv : HasDerivAt v (vp X) X)
    (hvp : HasDerivAt vp ((16+(physicalRW 6 X:ℂ))*v X-8*coRealU X) X) :
    HasDerivAt (fun Y => wronskian (coRealU Y) (coRealPrime Y) (v Y) (vp Y))
      (-8*(coRealU X)^2) X := by
  convert ((co_real_derivative X).mul hvp).sub (hv.mul (co_real_prime_derivative X)) using 1
  dsimp [wronskian]
  ring

end RWZ
