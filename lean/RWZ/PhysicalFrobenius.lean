import RWZ.LambertGlobalBound
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.RingTheory.PowerSeries.Derivative

/-! Actual physical Taylor data. The existing Lambert and recurrence modules
do not define these coefficients; this module extends their interfaces.
The source coordinate is q=exp X, whereas the Lambert coordinate is z=-q. -/
namespace RWZ
open Complex Finset PowerSeries
set_option maxRecDepth 2048

noncomputable def physicalTaylorCoeff (W : ℂ → ℂ) (j : ℕ) : ℂ :=
  (j.factorial : ℂ)⁻¹ * iteratedDeriv j W 0

noncomputable def physicalRWCoeff (L : ℝ) : ℕ → ℂ :=
  physicalTaylorCoeff (physicalComplexRW L)

noncomputable def physicalZerilliCoeff (lam : ℝ) : ℕ → ℂ :=
  physicalTaylorCoeff (physicalComplexZerilli lam)

noncomputable def physicalSourceCoeff (w : ℕ → ℂ) (j : ℕ) : ℂ := (-1)^j*w j

theorem physical_rw_taylor (L : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j => physicalRWCoeff L j*z^j) (physicalComplexRW L z) := by
  have h := Complex.hasSum_taylorSeries_on_ball
    (physical_complex_rw_analytic L).differentiableOn
    (show z ∈ Metric.ball (0:ℂ) 1 by simpa using hz)
  convert h using 1
  ext j
  simp [physicalRWCoeff, physicalTaylorCoeff, smul_eq_mul, mul_comm, mul_left_comm]

theorem physical_zerilli_taylor {lam : ℝ} (hlam : 0 < lam) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j => physicalZerilliCoeff lam j*z^j) (physicalComplexZerilli lam z) := by
  have h := Complex.hasSum_taylorSeries_on_ball
    (physical_complex_zerilli_analytic hlam).differentiableOn
    (show z ∈ Metric.ball (0:ℂ) 1 by simpa using hz)
  convert h using 1
  ext j
  simp [physicalZerilliCoeff, physicalTaylorCoeff, smul_eq_mul, mul_comm, mul_left_comm]

theorem physical_rw_source_taylor (L X : ℝ) (hX : X < 0) :
    HasSum (fun j => physicalSourceCoeff (physicalRWCoeff L) j*(Real.exp X:ℂ)^j)
      (physicalRW L X:ℂ) := by
  have hz : ‖-(Real.exp X:ℂ)‖ < 1 := by
    simpa using Real.exp_lt_one_iff.mpr hX
  have h := physical_rw_taylor L hz
  rw [physical_complex_rw_source L X hX] at h
  convert h using 1
  ext j
  unfold physicalSourceCoeff
  rw [show -(Real.exp X:ℂ) = (-1)*(Real.exp X:ℂ) by ring, mul_pow]
  ring

theorem physical_zerilli_source_taylor {lam : ℝ} (hlam : 0 < lam) (X : ℝ) (hX : X < 0) :
    HasSum (fun j => physicalSourceCoeff (physicalZerilliCoeff lam) j*(Real.exp X:ℂ)^j)
      (physicalZerilli lam X:ℂ) := by
  have hz : ‖-(Real.exp X:ℂ)‖ < 1 := by
    simpa using Real.exp_lt_one_iff.mpr hX
  have h := physical_zerilli_taylor hlam hz
  rw [physical_complex_zerilli_source lam X hlam hX] at h
  convert h using 1
  ext j
  unfold physicalSourceCoeff
  rw [show -(Real.exp X:ℂ) = (-1)*(Real.exp X:ℂ) by ring, mul_pow]
  ring

theorem physical_rw_coeff_zero (L : ℝ) : physicalRWCoeff L 0 = 0 := by
  simp [physicalRWCoeff, physicalTaylorCoeff, physicalComplexRW,
    complexRWPotential, physicalComplexRho, physical_lambert_zero]

theorem physical_zerilli_coeff_zero (lam : ℝ) : physicalZerilliCoeff lam 0 = 0 := by
  simp [physicalZerilliCoeff, physicalTaylorCoeff, physicalComplexZerilli,
    complexZerilliPotential, physicalComplexRho, physical_lambert_zero]

end RWZ
