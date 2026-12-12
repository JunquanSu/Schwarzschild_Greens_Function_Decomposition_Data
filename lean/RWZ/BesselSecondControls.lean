import RWZ.BesselSecondUniform
import RWZ.BesselSecondBasis

/-! Exact known answers and actual wrong-sign/log-coefficient controls.
These share the proof kernel and are not an independent analytic derivation. -/

namespace RWZ
open Complex Filter
open scoped Topology NNReal Real

theorem bessel_second_control_coefficients :
    besselSecondCoeff 0 0 = 1 ∧ besselSecondCoeff 0 1 = (5 / 4 : ℂ) ∧
      besselSecondCoeff 0 2 = (5 / 18 : ℂ) := by
  norm_num [besselSecondCoeff, besselRegularAuxCoeff, besselSecondWeight,
    besselSecondH, Nat.factorial_succ]

theorem bessel_second_control_rejects_wronskian_sign :
    besselSecondWronskian besselI1 besselSecondAux 1 ≠ (1 : ℂ) := by
  have hz : (1 : ℂ) ∈ Complex.slitPlane := by left; norm_num
  rw [bessel_second_aux_wronskian hz]
  norm_num

theorem bessel_second_control_regular_one_ne_zero : besselI1 1 ≠ 0 := by
  have hs : Summable besselRegularCoeff := by simpa using bessel_I1_summable 1
  have hc (n : ℕ) : 0 ≤ (besselRegularCoeff n).re := by
    have heq : besselRegularCoeff n =
        ((((2 : ℝ) ^ (2 * n + 1) * (n.factorial : ℝ) * ((n + 1).factorial : ℝ))⁻¹ : ℝ) : ℂ) := by
      simp [besselRegularCoeff]
    rw [heq, Complex.ofReal_re]
    positivity
  have hre : Summable (fun n => (besselRegularCoeff n).re) := Complex.reCLM.summable hs
  have hle := hre.sum_le_tsum ({0} : Finset ℕ) (fun n _ => hc n)
  have hhalf : (1 / 2 : ℝ) ≤ (besselI1 1).re := by
    unfold besselI1
    simp only [one_pow, mul_one, Complex.re_tsum hs]
    simpa [bessel_regular_coeff_zero] using hle
  intro hz
  rw [hz] at hhalf
  norm_num at hhalf

noncomputable def besselSecondWrongLog (z : ℂ) : ℂ :=
  besselSecondAux z + Complex.log z * besselI1 z

/-- Doubling the logarithmic coefficient changes the actual Wronskian at z=1. -/
theorem bessel_second_control_rejects_wrong_log :
    besselSecondWronskian besselI1 besselSecondWrongLog 1 ≠ (-1 : ℂ) := by
  have hz : (1 : ℂ) ∈ Complex.slitPlane := by left; norm_num
  have hd := (bessel_second_aux_hasDerivAt hz).add
    ((Complex.hasDerivAt_log hz).mul (bessel_I1_hasDerivAt 1))
  have hW : besselSecondWronskian besselI1 besselSecondWrongLog 1 =
      -1 + (besselI1 1) ^ 2 := by
    have h := bessel_second_aux_wronskian hz
    unfold besselSecondWronskian at h ⊢
    rw [show deriv besselSecondWrongLog 1 = _ from hd.deriv]
    unfold besselSecondWrongLog
    simp only [bessel_I1_deriv, bessel_second_aux_deriv hz] at h ⊢
    norm_num at h ⊢
    linear_combination h
  rw [hW]
  intro h
  have hzero : besselI1 1 ^ 2 = 0 := by linear_combination h
  exact pow_ne_zero 2 bessel_second_control_regular_one_ne_zero hzero

/-- Wronskian normalization alone does not fix the additive regular solution. -/
theorem bessel_second_control_shift_difference (c : ℂ) :
    Tendsto (fun z : ℂ => (besselSecondShifted c z - besselSecondAux z) / z)
      (𝓝[≠] 0) (𝓝 (c / 2)) := by
  have h := (tendsto_const_nhds (x := c)).mul bessel_I1_regular_normalization
  convert h using 1
  · funext z
    unfold besselSecondShifted
    ring
  · ring

theorem bessel_second_control_rejects_doubled_infinity :
    ¬ Tendsto (fun x : ℝ => 2 * ((Real.exp x * Real.sqrt x : ℂ) * besselK1Laplace (x : ℂ)))
      atTop (𝓝 (Real.sqrt (Real.pi / 2) : ℂ)) := by
  intro hw
  have h := bessel_K1_laplace_positive_unit_limit.const_mul (2 : ℂ)
  have heq := tendsto_nhds_unique h hw
  have hn : (Real.sqrt (Real.pi / 2) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.2 (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 2)))
  apply hn
  linear_combination heq

theorem bessel_second_control_rejects_extra_regular_shift (c : ℂ) (hc : c ≠ 0) :
    besselK1Canonical 1 + c * besselI1 1 ≠ besselK1Laplace 1 := by
  rw [bessel_K1_canonical_eq_laplace (by norm_num : 0 < (1 : ℂ).re)]
  intro h
  have hz : c * besselI1 1 = 0 := by linear_combination h
  exact (mul_ne_zero hc bessel_second_control_regular_one_ne_zero) hz

theorem bessel_second_control_rejects_derivative_infinity_sign :
    ¬ Tendsto (fun x : ℝ => (Real.exp x : ℂ) * deriv besselK1CanonicalState (x : ℂ))
      atTop (𝓝 (Real.sqrt (Real.pi / 2) : ℂ)) := by
  intro hw
  have heq := tendsto_nhds_unique bessel_K1_canonical_state_deriv_positive_unit_limit hw
  have hn : (Real.sqrt (Real.pi / 2) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.2 (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 2)))
  apply hn
  linear_combination -(1 / 2 : ℂ) * heq

#print axioms bessel_second_series_analytic
#print axioms bessel_second_series_hasDerivAt
#print axioms bessel_second_aux_analytic
#print axioms bessel_second_aux_ode
#print axioms bessel_second_aux_wronskian
#print axioms bessel_second_state_wronskian
#print axioms bessel_second_lift_full_jump
#print axioms bessel_second_lift_half_jump
#print axioms bessel_K1_frobenius_DLMF_formula
#print axioms bessel_K1_frobenius_ode
#print axioms bessel_K1_frobenius_wronskian
#print axioms bessel_K1_frobenius_state_wronskian
#print axioms bessel_second_control_coefficients
#print axioms bessel_second_control_rejects_wronskian_sign
#print axioms bessel_second_control_rejects_wrong_log
#print axioms bessel_second_control_shift_difference
#print axioms bessel_second_laplace_integrable
#print axioms bessel_second_laplace_moment_hasDerivAt
#print axioms bessel_second_laplace_analytic
#print axioms bessel_K1_laplace_bound
#print axioms bessel_K1_laplace_ode
#print axioms bessel_K1_laplace_positive_unit_limit
#print axioms bessel_second_control_rejects_doubled_infinity
#print axioms bessel_K1_laplace_pole_limit
#print axioms bessel_K1_laplace_deriv_pole_limit
#print axioms bessel_K1_laplace_wronskian
#print axioms bessel_K1_laplace_state_wronskian
#print axioms bessel_second_connection_cramer
#print axioms bessel_second_physical_shift_explicit
#print axioms bessel_K1_canonical_eq_laplace
#print axioms bessel_K1_canonical_analytic
#print axioms bessel_K1_canonical_ode
#print axioms bessel_K1_canonical_wronskian
#print axioms bessel_K1_canonical_state_wronskian
#print axioms bessel_K1_canonical_full_jump
#print axioms bessel_K1_canonical_half_jump
#print axioms bessel_K1_canonical_lift_analytic
#print axioms bessel_K1_canonical_positive_unit_limit
#print axioms bessel_K1_canonical_deriv_positive_unit_limit
#print axioms bessel_K1_canonical_state_positive_unit_limit
#print axioms bessel_K1_canonical_state_deriv_positive_unit_limit
#print axioms bessel_K1_canonical_uniform_value_bound
#print axioms bessel_K1_canonical_uniform_deriv_bound
#print axioms bessel_second_control_rejects_extra_regular_shift
#print axioms bessel_second_control_rejects_derivative_infinity_sign
#print axioms bessel_K1_unit_recessive_value_limit
#print axioms bessel_K1_unit_recessive_deriv_limit
#print axioms bessel_second_scaled_basis_wronskian

end RWZ
