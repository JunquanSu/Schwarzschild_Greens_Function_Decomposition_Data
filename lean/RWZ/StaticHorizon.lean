import RWZ.StaticHorizonPolynomial
import RWZ.StaticHorizonCoefficients

namespace RWZ
open Polynomial
set_option maxHeartbeats 2000000

/-- The constructed finite polynomial for ell=d+2. Its horizon-centered
coefficients are determined by the exact static radial recurrence. -/
noncomputable def staticRWPolynomial (d : ℕ) : ℝ[X] :=
  X^3*(staticHorizonAux d).comp (X-1)

theorem static_rw_polynomial_unit (d : ℕ) : (staticRWPolynomial d).eval 1 = 1 := by
  simp [staticRWPolynomial,eval_comp,static_horizon_aux_unit]

theorem static_rw_polynomial_positive (d : ℕ) (r : ℝ) (hr : 1 < r) :
    0 < (staticRWPolynomial d).eval r := by
  simp only [staticRWPolynomial,eval_mul,eval_pow,eval_X,eval_comp,eval_sub,eval_one]
  exact mul_pos (pow_pos (lt_trans zero_lt_one hr) 3) (static_horizon_aux_pos d (r-1) (by linarith))

theorem static_rw_polynomial_cleared_ode (d : ℕ) (r : ℝ) :
    r^2*(r-1)*(staticRWPolynomial d).derivative.derivative.eval r+
      r*(staticRWPolynomial d).derivative.eval r-
      ((((d:ℝ)+2)*((d:ℝ)+3))*r-3)*(staticRWPolynomial d).eval r = 0 := by
  have h := static_horizon_aux_ode d (r-1)
  norm_num [staticRWPolynomial,derivative_mul,derivative_pow,derivative_comp,eval_comp]
  linear_combination r^4*h

/-- Actual global zero-frequency RW canonical field, at every real tortoise
point, identified through the actual recurrence state and global IVP. -/
theorem static_rw_canonical (d : ℕ) :
    canonicalHorizon (physicalRWExpansion (multipoleL (d+2))) 0 = staticHorizonWave (staticRWPolynomial d) := by
  have hL : multipoleL (d+2) = ((d:ℝ)+2)*((d:ℝ)+3) := by
    unfold multipoleL
    push_cast
    ring
  apply static_horizon_polynomial_eq_canonical
  · intro r _
    rw [hL]
    exact static_rw_polynomial_cleared_ode d r
  · exact static_rw_polynomial_unit d
  · intro r hr
    exact ne_of_gt (static_rw_polynomial_positive d r hr)

noncomputable def staticRWHorizonPolynomial (ell : ℕ) : ℝ[X] := staticRWPolynomial (ell-2)

theorem static_rw_canonical_ell (ell : ℕ) (hell : 2 ≤ ell) (x : ℝ) :
    canonicalHorizon (physicalRWExpansion (multipoleL ell)) 0 x =
      (((staticRWHorizonPolynomial ell).eval (exteriorRho x):ℝ):ℂ) := by
  have he : ell-2+2 = ell := by omega
  have h := congrFun (static_rw_canonical (ell-2)) x
  simpa only [he,staticHorizonWave,staticRWHorizonPolynomial] using h

/-- Closed finite binomial formula, with no recurrence evaluation required. -/
theorem static_rw_polynomial_closed (d : ℕ) :
    staticRWPolynomial d = X^3*(∑ m ∈ Finset.range (d+1),
      C ((Nat.choose d m:ℝ)*(Nat.choose (d+4+m) m:ℝ))*X^m).comp (X-1) := by
  simp only [staticRWPolynomial,staticHorizonAux,static_horizon_coeff_choose]

theorem static_horizon_aux_degree (d : ℕ) : (staticHorizonAux d).natDegree = d := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [static_horizon_aux_coeff,static_horizon_coeff_tail d n hn]
  · apply le_natDegree_of_ne_zero
    rw [static_horizon_aux_coeff]
    exact ne_of_gt (static_horizon_coeff_pos d d le_rfl)

theorem static_rw_polynomial_leading (d : ℕ) :
    (staticRWPolynomial d).leadingCoeff = (Nat.choose (2*d+4) d:ℝ) := by
  have hq : (X-1:ℝ[X]).natDegree ≠ 0 := by
    change (X-C (1:ℝ)).natDegree ≠ 0
    rw [natDegree_X_sub_C]
    norm_num
  have hlead : (X-1:ℝ[X]).leadingCoeff = 1 := (monic_X_sub_C (1:ℝ)).leadingCoeff
  rw [staticRWPolynomial,leadingCoeff_mul,leadingCoeff_pow,leadingCoeff_X,one_pow,one_mul,
    leadingCoeff_comp hq,hlead,one_pow,mul_one]
  change (staticHorizonAux d).coeff (staticHorizonAux d).natDegree = _
  rw [static_horizon_aux_degree,static_horizon_aux_coeff,static_horizon_top_coefficient]

theorem static_rw_polynomial_leading_factorial (d : ℕ) :
    (staticRWPolynomial d).leadingCoeff =
      ((2*d+4).factorial:ℝ)/((d.factorial:ℝ)*((d+4).factorial:ℝ)) := by
  rw [static_rw_polynomial_leading]
  have h := Nat.choose_mul_factorial_mul_factorial (show d ≤ 2*d+4 by omega)
  rw [show 2*d+4-d=d+4 by omega] at h
  have hr : (Nat.choose (2*d+4) d:ℝ)*(d.factorial:ℝ)*((d+4).factorial:ℝ) = ((2*d+4).factorial:ℝ) := by
    exact_mod_cast h
  apply (eq_div_iff (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero d)
    (by exact_mod_cast Nat.factorial_ne_zero (d+4)))).mpr
  simpa only [mul_assoc] using hr

theorem static_rw_polynomial_degree (d : ℕ) : (staticRWPolynomial d).natDegree = d+3 := by
  have hn : (X^3:ℝ[X]).leadingCoeff*((staticHorizonAux d).comp (X-1)).leadingCoeff ≠ 0 := by
    rw [←leadingCoeff_mul]
    change (staticRWPolynomial d).leadingCoeff ≠ 0
    rw [static_rw_polynomial_leading]
    exact_mod_cast (Nat.choose_pos (show d ≤ 2*d+4 by omega)).ne'
  rw [staticRWPolynomial,natDegree_mul' hn,natDegree_comp,static_horizon_aux_degree]
  have hq : (X-1:ℝ[X]).natDegree = 1 := by
    change (X-C (1:ℝ)).natDegree = 1
    exact natDegree_X_sub_C 1
  rw [hq,natDegree_X_pow,mul_one]
  omega

theorem static_rw_horizon_leading (ell : ℕ) (hell : 2 ≤ ell) :
    (staticRWHorizonPolynomial ell).leadingCoeff =
      ((2*ell).factorial:ℝ)/(((ell-2).factorial:ℝ)*((ell+2).factorial:ℝ)) := by
  have h := static_rw_polynomial_leading_factorial (ell-2)
  simpa only [staticRWHorizonPolynomial,show 2*(ell-2)+4=2*ell by omega,
    show ell-2+4=ell+2 by omega] using h

end RWZ
