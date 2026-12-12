import RWZ.BesselSecondStateInfinity

/-! Unit recessive state and exact two-column determinant. The regular
column's printed scaling does not assert an unproved I1 infinity expansion. -/

namespace RWZ
open Complex Filter Set
open scoped Topology NNReal Real

noncomputable def besselSecondUnitConstant : ℂ := (Real.sqrt (Real.pi / 2) : ℂ)

theorem bessel_second_unit_constant_ne_zero : besselSecondUnitConstant ≠ 0 := by
  unfold besselSecondUnitConstant
  exact_mod_cast ne_of_gt (Real.sqrt_pos.2 (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 2)))

noncomputable def besselK1UnitRecessiveState (z : ℂ) : ℂ :=
  besselSecondUnitConstant⁻¹ * besselK1CanonicalState z

noncomputable def besselSecondScaledRegularState (z : ℂ) : ℂ :=
  (2 * besselSecondUnitConstant) * besselSecondRegularState z

theorem bessel_K1_unit_recessive_value_limit :
    Tendsto (fun x : ℝ => (Real.exp x : ℂ) * besselK1UnitRecessiveState (x : ℂ))
      atTop (𝓝 (1 : ℂ)) := by
  have h := bessel_K1_canonical_state_positive_unit_limit.const_mul besselSecondUnitConstant⁻¹
  change Tendsto _ _ (𝓝 (besselSecondUnitConstant⁻¹ * besselSecondUnitConstant)) at h
  rw [inv_mul_cancel₀ bessel_second_unit_constant_ne_zero] at h
  convert h using 1
  funext x
  unfold besselK1UnitRecessiveState
  ring

theorem bessel_K1_unit_recessive_deriv {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    deriv besselK1UnitRecessiveState z = besselSecondUnitConstant⁻¹ * deriv besselK1CanonicalState z := by
  have h := (bessel_second_sqrt_hasDerivAt hz).differentiableAt.mul
    (bessel_K1_canonical_analytic z hz).differentiableAt
  exact (h.hasDerivAt.const_mul besselSecondUnitConstant⁻¹).deriv

theorem bessel_K1_unit_recessive_deriv_limit :
    Tendsto (fun x : ℝ => (Real.exp x : ℂ) * deriv besselK1UnitRecessiveState (x : ℂ))
      atTop (𝓝 (-1 : ℂ)) := by
  have h := bessel_K1_canonical_state_deriv_positive_unit_limit.const_mul besselSecondUnitConstant⁻¹
  change Tendsto _ _ (𝓝 (besselSecondUnitConstant⁻¹ * -besselSecondUnitConstant)) at h
  rw [mul_neg, inv_mul_cancel₀ bessel_second_unit_constant_ne_zero] at h
  apply h.congr'
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
  rw [bessel_K1_unit_recessive_deriv (Or.inl (by simpa only [Complex.ofReal_re] using hx))]
  ring

theorem bessel_second_scaled_basis_wronskian {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    besselSecondWronskian besselSecondScaledRegularState besselK1UnitRecessiveState z = -2 := by
  have hI := (bessel_second_sqrt_hasDerivAt hz).mul (bessel_I1_hasDerivAt z)
  have hK := (bessel_second_sqrt_hasDerivAt hz).mul
    ((bessel_K1_canonical_analytic z hz).differentiableAt.hasDerivAt)
  have hscale : besselSecondWronskian besselSecondScaledRegularState besselK1UnitRecessiveState z =
      (2 * besselSecondUnitConstant) * besselSecondUnitConstant⁻¹ *
        besselSecondWronskian besselSecondRegularState besselK1CanonicalState z := by
    unfold besselSecondWronskian
    rw [show deriv besselSecondScaledRegularState z = _ from
      (hI.const_mul (2 * besselSecondUnitConstant)).deriv,
      show deriv besselK1UnitRecessiveState z = _ from
        (hK.const_mul besselSecondUnitConstant⁻¹).deriv,
      show deriv besselSecondRegularState z = _ from hI.deriv,
      show deriv besselK1CanonicalState z = _ from hK.deriv]
    unfold besselSecondScaledRegularState besselK1UnitRecessiveState
    ring
  rw [hscale, bessel_K1_canonical_state_wronskian hz]
  field_simp [bessel_second_unit_constant_ne_zero]

end RWZ
