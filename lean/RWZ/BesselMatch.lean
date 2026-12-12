import RWZ.BesselBoundsBasis
import RWZ.BesselBoundsComplexSectors

/-! Actual comparison Cauchy Green kernel for the frozen physical Bessel
basis. W=P U'-P'U=-2. Primary sign convention DLMF1.13.4/1.13.10.
No kernel estimate or perturbed physical solution is assumed. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

noncomputable def besselMatchColumn (recessive : Bool) : ℂ → ℂ :=
  if recessive then besselK1UnitRecessiveState else besselSecondScaledRegularState

noncomputable def besselMatchScale (recessive : Bool) : ℂ :=
  if recessive then besselSecondUnitConstant⁻¹ else 2 * besselSecondUnitConstant

theorem bessel_match_column_eq (b : Bool) :
    besselMatchColumn b = fun z => besselMatchScale b * besselBoundsState b z := by
  cases b <;> rfl

theorem bessel_match_column_analytic (b : Bool) :
    AnalyticOnNhd ℂ (besselMatchColumn b) Complex.slitPlane := by
  rw [bessel_match_column_eq]
  exact analyticOnNhd_const.mul (bessel_bounds_state_analytic b)

theorem bessel_match_column_deriv (b : Bool) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    deriv (besselMatchColumn b) z = besselMatchScale b * besselBoundsFirst b z := by
  rw [bessel_match_column_eq]
  exact ((bessel_bounds_state_hasDerivAt b hz).const_mul (besselMatchScale b)).deriv

theorem bessel_match_column_ode (b : Bool) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    deriv (deriv (besselMatchColumn b)) z = (1 + 3 / (4 * z ^ 2)) * besselMatchColumn b z := by
  have heq : deriv (besselMatchColumn b) =ᶠ[𝓝 z] fun w =>
      besselMatchScale b * besselBoundsFirst b w := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
    exact bessel_match_column_deriv b hw
  rw [heq.deriv_eq, ((bessel_bounds_first_hasDerivAt b hz).const_mul (besselMatchScale b)).deriv,
    bessel_match_column_eq]
  ring

theorem bessel_match_actual_wronskian {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    besselMatchColumn false z * deriv (besselMatchColumn true) z -
      deriv (besselMatchColumn false) z * besselMatchColumn true z = -2 :=
  bessel_second_scaled_basis_wronskian hz

noncomputable def besselMatchKernel (z w : ℂ) : ℂ :=
  (besselMatchColumn false z * besselMatchColumn true w -
    besselMatchColumn true z * besselMatchColumn false w) / 2

noncomputable def besselMatchKernelFirst (z w : ℂ) : ℂ :=
  (deriv (besselMatchColumn false) z * besselMatchColumn true w -
    deriv (besselMatchColumn true) z * besselMatchColumn false w) / 2

theorem bessel_match_kernel_hasDerivAt {z : ℂ} (hz : z ∈ Complex.slitPlane) (w : ℂ) :
    HasDerivAt (fun v => besselMatchKernel v w) (besselMatchKernelFirst z w) z := by
  exact ((((bessel_match_column_analytic false z hz).differentiableAt.hasDerivAt).mul_const _).sub
    (((bessel_match_column_analytic true z hz).differentiableAt.hasDerivAt).mul_const _)).div_const 2

theorem bessel_match_kernel_first_hasDerivAt {z : ℂ} (hz : z ∈ Complex.slitPlane) (w : ℂ) :
    HasDerivAt (fun v => besselMatchKernelFirst v w)
      ((1 + 3 / (4 * z ^ 2)) * besselMatchKernel z w) z := by
  have h0 := ((bessel_match_column_analytic false).deriv z hz).differentiableAt.hasDerivAt
  have h1 := ((bessel_match_column_analytic true).deriv z hz).differentiableAt.hasDerivAt
  rw [bessel_match_column_ode false hz] at h0
  rw [bessel_match_column_ode true hz] at h1
  convert ((h0.mul_const _).sub (h1.mul_const _)).div_const 2 using 1
  dsimp [besselMatchKernel]
  ring

theorem bessel_match_kernel_diagonal (w : ℂ) : besselMatchKernel w w = 0 := by
  unfold besselMatchKernel
  ring

/-- The actual source derivative is +1, fixed by the actual W=-2. -/
theorem bessel_match_kernel_first_diagonal {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    besselMatchKernelFirst w w = 1 := by
  have h := bessel_match_actual_wronskian hw
  unfold besselMatchKernelFirst
  linear_combination -(1 / 2 : ℂ) * h

theorem bessel_match_kernel_antisymmetric (z w : ℂ) : besselMatchKernel z w = -besselMatchKernel w z := by
  unfold besselMatchKernel
  ring

/-- Both actual rows on a fixed-width high imaginary strip. -/
theorem bessel_match_kernel_strip_rows {A : ℝ} {z w : ℂ}
    (hzy : 1 ≤ |z.im|) (hzx : |z.re| ≤ A) (hwy : 1 ≤ |w.im|) (hwx : |w.re| ≤ A) :
    ‖besselMatchKernel z w‖ ≤
      (‖2 * besselSecondUnitConstant‖ * besselBoundsStripConstant false A) *
        (‖besselSecondUnitConstant⁻¹‖ * besselBoundsStripConstant true A) ∧
    ‖besselMatchKernelFirst z w‖ ≤
      (‖2 * besselSecondUnitConstant‖ * besselBoundsStripConstant false A) *
        (‖besselSecondUnitConstant⁻¹‖ * besselBoundsStripConstant true A) := by
  have hPz := bessel_bounds_scaled_regular_strip hzy hzx
  have hUz := bessel_bounds_unit_recessive_strip hzy hzx
  have hPw := bessel_bounds_scaled_regular_strip hwy hwx
  have hUw := bessel_bounds_unit_recessive_strip hwy hwx
  have hP : 0 ≤ ‖2 * besselSecondUnitConstant‖ * besselBoundsStripConstant false A := by
    unfold besselBoundsStripConstant
    positivity
  have hU : 0 ≤ ‖besselSecondUnitConstant⁻¹‖ * besselBoundsStripConstant true A := by
    unfold besselBoundsStripConstant
    positivity
  have hbound {p q r s : ℂ} (hp : ‖p‖ ≤ ‖2 * besselSecondUnitConstant‖ * besselBoundsStripConstant false A)
      (hq : ‖q‖ ≤ ‖besselSecondUnitConstant⁻¹‖ * besselBoundsStripConstant true A)
      (hr : ‖r‖ ≤ ‖besselSecondUnitConstant⁻¹‖ * besselBoundsStripConstant true A)
      (hs : ‖s‖ ≤ ‖2 * besselSecondUnitConstant‖ * besselBoundsStripConstant false A) :
      ‖(p * q - r * s) / (2 : ℂ)‖ ≤
        (‖2 * besselSecondUnitConstant‖ * besselBoundsStripConstant false A) *
          (‖besselSecondUnitConstant⁻¹‖ * besselBoundsStripConstant true A) := by
    have h := norm_sub_le (p * q) (r * s)
    rw [norm_mul, norm_mul] at h
    have h1 := mul_le_mul hp hq (norm_nonneg _) hP
    have h2 := mul_le_mul hr hs (norm_nonneg _) hU
    rw [norm_div]
    norm_num only [norm_ofNat]
    nlinarith
  exact ⟨hbound hPz.1 hUw.1 hUz.1 hPw.1, hbound hPz.2 hUw.1 hUz.2 hPw.1⟩

end RWZ
