import RWZ.BesselSecondBasis
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Actual scaled Bessel equation for the strip-bound construction

Primary equation: DLMF10.25.1 at order one. The actual canonical functions
are inherited unchanged from BesselRegular/BesselSecond. No state bound
or asymptotic statement is a premise.
-/

namespace RWZ
open Complex Filter Set
open scoped Topology NNReal Real

noncomputable def besselBoundsRaw (second : Bool) : ℂ → ℂ :=
  if second then besselK1Canonical else besselI1

noncomputable def besselBoundsState (second : Bool) (z : ℂ) : ℂ :=
  besselSecondSqrt z * besselBoundsRaw second z

noncomputable def besselBoundsFirst (second : Bool) (z : ℂ) : ℂ :=
  (besselSecondSqrt z * (z⁻¹ / 2)) * besselBoundsRaw second z +
    besselSecondSqrt z * deriv (besselBoundsRaw second) z

theorem bessel_bounds_raw_analytic (second : Bool) :
    AnalyticOnNhd ℂ (besselBoundsRaw second) Complex.slitPlane := by
  cases second
  · exact fun z _ => bessel_I1_analytic z
  · exact bessel_K1_canonical_analytic

theorem bessel_bounds_raw_ode (second : Bool) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z ^ 2 * deriv (deriv (besselBoundsRaw second)) z + z * deriv (besselBoundsRaw second) z -
      (z ^ 2 + 1) * besselBoundsRaw second z = 0 := by
  cases second
  · exact bessel_I1_modified_bessel_ode z
  · exact bessel_K1_canonical_ode hz

theorem bessel_bounds_sqrt_analytic : AnalyticOnNhd ℂ besselSecondSqrt Complex.slitPlane := by
  apply DifferentiableOn.analyticOnNhd _ Complex.isOpen_slitPlane
  intro z hz
  exact (bessel_second_sqrt_hasDerivAt hz).differentiableAt.differentiableWithinAt

theorem bessel_bounds_state_analytic (second : Bool) :
    AnalyticOnNhd ℂ (besselBoundsState second) Complex.slitPlane := by
  exact bessel_bounds_sqrt_analytic.mul (bessel_bounds_raw_analytic second)

theorem bessel_bounds_state_hasDerivAt (second : Bool) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (besselBoundsState second) (besselBoundsFirst second z) z :=
  (bessel_second_sqrt_hasDerivAt hz).mul ((bessel_bounds_raw_analytic second z hz).differentiableAt.hasDerivAt)

theorem bessel_bounds_first_hasDerivAt (second : Bool) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (besselBoundsFirst second)
      ((1 + 3 / (4 * z ^ 2)) * besselBoundsState second z) z := by
  have hn := Complex.slitPlane_ne_zero hz
  have hS := bessel_second_sqrt_hasDerivAt hz
  have hF := (bessel_bounds_raw_analytic second z hz).differentiableAt.hasDerivAt
  have hF' := ((bessel_bounds_raw_analytic second).deriv z hz).differentiableAt.hasDerivAt
  have hP := hS.mul (((hasDerivAt_id z).inv hn).div_const 2)
  have h := (hP.mul hF).add (hS.mul hF')
  convert h using 1
  dsimp only [id, besselBoundsState]
  have hODE := bessel_bounds_raw_ode second hz
  have hU : z * z⁻¹ = 1 := mul_inv_cancel₀ hn
  simp only [div_eq_mul_inv, inv_pow]
  linear_combination -(besselSecondSqrt z * z⁻¹ ^ 2) * hODE -
    besselSecondSqrt z * (-(z * z⁻¹ + 1) * deriv (deriv (besselBoundsRaw second)) z -
      z⁻¹ * deriv (besselBoundsRaw second) z + (z * z⁻¹ + 1) * besselBoundsRaw second z) * hU

theorem bessel_bounds_state_deriv (second : Bool) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    deriv (besselBoundsState second) z = besselBoundsFirst second z :=
  (bessel_bounds_state_hasDerivAt second hz).deriv

theorem bessel_bounds_state_deriv_two (second : Bool) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    deriv (deriv (besselBoundsState second)) z =
      (1 + 3 / (4 * z ^ 2)) * besselBoundsState second z := by
  have heq : deriv (besselBoundsState second) =ᶠ[𝓝 z] besselBoundsFirst second := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
    exact bessel_bounds_state_deriv second hw
  exact heq.deriv_eq.trans (bessel_bounds_first_hasDerivAt second hz).deriv

end RWZ
