import RWZ.Algebra
import RWZ.Convergence

namespace RWZ
open Real

/-- Exact RW regularized leading Wronskian. -/
noncomputable def leadingNIAW (θ : ℝ) : ℂ := (Real.sin θ:ℂ)-2*Complex.I*(Real.cos θ:ℂ)

theorem leading_nia_norm (θ : ℝ) : 1 ≤ ‖leadingNIAW θ‖ := by
  have hs : ‖leadingNIAW θ‖^2 = 1+3*Real.cos θ^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [leadingNIAW]
    simp [-Complex.ofReal_sin,-Complex.ofReal_cos]
    nlinarith [sin_sq_add_cos_sq θ]
  nlinarith [sq_nonneg (Real.cos θ),norm_nonneg (leadingNIAW θ)]

/-- The exact monodromy/exterior leading data give the stated Wronskian sign. -/
theorem leading_nia_wronskian_identity (θ : ℝ) :
    -(Real.sin θ:ℂ)-2*Complex.I*Complex.exp (Complex.I*θ) = leadingNIAW θ := by
  rw [mul_comm Complex.I (θ:ℂ),Complex.exp_mul_I]
  unfold leadingNIAW
  apply Complex.ext <;> simp <;> ring

/-- Uniform leading-N1 denominator control after a concrete full error estimate.
This does not prove the physical matching estimate supplying that error. -/
theorem nia_denominator_from_error (θ : ℝ) (W : ℂ)
    (herror : ‖W-leadingNIAW θ‖ ≤ 1/2) : 1/2 ≤ ‖W‖ := by
  have h := denominator_stability (leadingNIAW θ) (W-leadingNIAW θ) (leading_nia_norm θ) herror
  simpa using h
end RWZ
