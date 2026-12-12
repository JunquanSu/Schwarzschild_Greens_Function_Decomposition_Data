import RWZ.BesselSecondSolution

/-! Log-plane lift and square-root states, with ordered W=f g'-f'g.
DLMF10.34.5 is the primary sign convention for the continuation target. -/

namespace RWZ
open Complex Filter
open scoped Topology NNReal Real

/-- Actual holomorphic square root on the slit plane, specified by the principal log. -/
noncomputable def besselSecondSqrt (z : ℂ) : ℂ := Complex.exp (Complex.log z / 2)

theorem bessel_second_sqrt_sq {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    besselSecondSqrt z ^ 2 = z := by
  unfold besselSecondSqrt
  rw [pow_two, ← Complex.exp_add]
  convert Complex.exp_log (Complex.slitPlane_ne_zero hz) using 1
  congr 1
  ring

theorem bessel_second_sqrt_hasDerivAt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt besselSecondSqrt (besselSecondSqrt z * (z⁻¹ / 2)) z := by
  exact ((Complex.hasDerivAt_log hz).div_const 2).cexp

noncomputable def besselSecondRegularState (z : ℂ) : ℂ := besselSecondSqrt z * besselI1 z
noncomputable def besselSecondAuxState (z : ℂ) : ℂ := besselSecondSqrt z * besselSecondAux z

theorem bessel_second_state_wronskian {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    besselSecondWronskian besselSecondRegularState besselSecondAuxState z = -1 := by
  have hI := (bessel_second_sqrt_hasDerivAt hz).mul (bessel_I1_hasDerivAt z)
  have hJ := (bessel_second_sqrt_hasDerivAt hz).mul (bessel_second_aux_hasDerivAt hz)
  have hscale : besselSecondWronskian besselSecondRegularState besselSecondAuxState z =
      besselSecondSqrt z ^ 2 * besselSecondWronskian besselI1 besselSecondAux z := by
    unfold besselSecondWronskian
    rw [show deriv besselSecondRegularState z = _ from hI.deriv,
      show deriv besselSecondAuxState z = _ from hJ.deriv,
      bessel_second_aux_deriv hz, bessel_I1_deriv]
    unfold besselSecondRegularState besselSecondAuxState
    ring
  rw [hscale, bessel_second_sqrt_sq hz, bessel_second_aux_wronskian hz]
  field_simp [Complex.slitPlane_ne_zero hz]

theorem bessel_second_I1_odd (z : ℂ) : besselI1 (-z) = -besselI1 z := by
  rw [bessel_I1_eq_aux, bessel_I1_eq_aux]
  simp only [neg_sq]
  ring

/-- The second solution as an actual entire function of the log-coordinate. -/
noncomputable def besselSecondLogLift (w : ℂ) : ℂ :=
  Complex.exp (-w) + w * besselI1 (Complex.exp w) -
    (Complex.exp w / 4) * besselSecondSeries 0 ((Complex.exp w) ^ 2 / 4)

theorem bessel_second_lift_analytic (w : ℂ) : AnalyticAt ℂ besselSecondLogLift w := by
  have hd : DifferentiableOn ℂ besselSecondLogLift Set.univ := by
    intro v _
    apply DifferentiableAt.differentiableWithinAt
    unfold besselSecondLogLift
    have hI := (bessel_I1_analytic (Complex.exp v)).differentiableAt.comp v
      (Complex.differentiable_exp v)
    have hQ : DifferentiableAt ℂ (fun w : ℂ => (Complex.exp w) ^ 2 / 4) v := by fun_prop
    have hB := (bessel_second_series_analytic 0 ((Complex.exp v) ^ 2 / 4)).differentiableAt.comp v hQ
    fun_prop
  exact hd.analyticOnNhd isOpen_univ w (Set.mem_univ w)

theorem bessel_second_lift_principal {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    besselSecondLogLift (Complex.log z) = besselSecondAux z := by
  unfold besselSecondLogLift besselSecondAux
  rw [Complex.exp_neg, Complex.exp_log (Complex.slitPlane_ne_zero hz)]

theorem bessel_second_lift_full_jump (w : ℂ) :
    besselSecondLogLift (w + 2 * Real.pi * Complex.I) = besselSecondLogLift w +
      (2 * Real.pi * Complex.I) * besselI1 (Complex.exp w) := by
  have he : Complex.exp (w + 2 * Real.pi * Complex.I) = Complex.exp w := by
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  unfold besselSecondLogLift
  rw [show -(w + 2 * Real.pi * Complex.I) = -w - 2 * Real.pi * Complex.I by ring,
    Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, he]
  ring

theorem bessel_second_lift_half_jump (w : ℂ) :
    besselSecondLogLift (w + Real.pi * Complex.I) = -besselSecondLogLift w -
      (Real.pi * Complex.I) * besselI1 (Complex.exp w) := by
  have he : Complex.exp (w + Real.pi * Complex.I) = -Complex.exp w := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  unfold besselSecondLogLift
  rw [show -(w + Real.pi * Complex.I) = -w - Real.pi * Complex.I by ring,
    Complex.exp_sub, Complex.exp_pi_mul_I, he, bessel_second_I1_odd]
  simp only [div_neg, div_one, neg_sq]
  ring

end RWZ
