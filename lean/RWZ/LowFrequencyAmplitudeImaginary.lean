import RWZ.LowFrequencyAmplitudeJet
import Mathlib.Analysis.RCLike.Lemmas

namespace RWZ
open Polynomial Complex
open scoped ComplexConjugate

theorem low_frequency_amplitude_complex_raise (ell : ℕ) (z : ℂ) :
    (lowFrequencyAmplitudeComplexPolynomial (ell+1)).eval z =
      (z+2*(ell:ℂ)+1)*(lowFrequencyAmplitudeComplexPolynomial ell).eval z-
        z*(lowFrequencyAmplitudeComplexPolynomial ell).derivative.eval z := by
  simp [lowFrequencyAmplitudeComplexPolynomial,lowFrequencyAmplitudePolynomial,
    lowFrequencyAmplitudeRaise,←derivative_map]
  ring <;> simp

theorem low_frequency_amplitude_complex_raise_first (ell : ℕ) (z : ℂ) :
    (lowFrequencyAmplitudeComplexPolynomial (ell+1)).derivative.eval z =
      (lowFrequencyAmplitudeComplexPolynomial ell).eval z+
        (z+2*(ell:ℂ))*(lowFrequencyAmplitudeComplexPolynomial ell).derivative.eval z-
          z*(lowFrequencyAmplitudeComplexPolynomial ell).derivative.derivative.eval z := by
  simp [lowFrequencyAmplitudeComplexPolynomial,lowFrequencyAmplitudePolynomial,
    lowFrequencyAmplitudeRaise,←derivative_map,derivative_sub,derivative_mul,derivative_add]
  ring

/-- Exact outgoing/opposite-reference Wronskian polynomial, all ell.
It gives the missing nonvanishing on the imaginary scaled axis. -/
theorem low_frequency_amplitude_spherical_wronskian (ell : ℕ) (z : ℂ) :
    2*(lowFrequencyAmplitudeComplexPolynomial ell).eval z*(lowFrequencyAmplitudeComplexPolynomial ell).eval (-z)-
      (lowFrequencyAmplitudeComplexPolynomial ell).eval z*(lowFrequencyAmplitudeComplexPolynomial ell).derivative.eval (-z)-
        (lowFrequencyAmplitudeComplexPolynomial ell).eval (-z)*(lowFrequencyAmplitudeComplexPolynomial ell).derivative.eval z =
      2*(-1:ℂ)^ell*z^(2*ell) := by
  induction ell with
  | zero => norm_num [lowFrequencyAmplitudeComplexPolynomial,lowFrequencyAmplitudePolynomial]
  | succ ell ih =>
    have hp := low_frequency_amplitude_complex_ode ell z
    have hm := low_frequency_amplitude_complex_ode ell (-z)
    rw [low_frequency_amplitude_complex_raise,low_frequency_amplitude_complex_raise,
      low_frequency_amplitude_complex_raise_first,low_frequency_amplitude_complex_raise_first]
    have hn : 2*(ell+1)=2*ell+2 := by omega
    rw [hn,pow_add,pow_succ]
    linear_combination
      ((-z+2*(ell:ℂ)+1)*(lowFrequencyAmplitudeComplexPolynomial ell).eval (-z)+
        z*(lowFrequencyAmplitudeComplexPolynomial ell).derivative.eval (-z))*hp+
      ((z+2*(ell:ℂ)+1)*(lowFrequencyAmplitudeComplexPolynomial ell).eval z-
        z*(lowFrequencyAmplitudeComplexPolynomial ell).derivative.eval z)*hm-z^2*ih

theorem low_frequency_amplitude_complex_conj (ell : ℕ) (z : ℂ) :
    (lowFrequencyAmplitudeComplexPolynomial ell).eval (conj z) =
      conj ((lowFrequencyAmplitudeComplexPolynomial ell).eval z) := by
  simpa [lowFrequencyAmplitudeComplexPolynomial,←aeval_def] using
    (Polynomial.aeval_conj (lowFrequencyAmplitudePolynomial ell) z)

/-- No reference polynomial root on the full imaginary scaled axis.
This is needed by an actual lateral-ray comparison; it alone is not a
Jost matching theorem or a uniform actual-sheet error bound. -/
theorem low_frequency_amplitude_imaginary_ne_zero (ell : ℕ) (y : ℝ) :
    (lowFrequencyAmplitudeComplexPolynomial ell).eval ((y:ℂ)*Complex.I) ≠ 0 := by
  by_cases hy : y=0
  · subst y
    simp only [Complex.ofReal_zero,zero_mul,low_frequency_amplitude_complex_zero]
    unfold lowFrequencyActualUPConstant
    exact_mod_cast (Nat.doubleFactorial_pos (2*ell-1)).ne'
  · intro hz
    have hneg : (lowFrequencyAmplitudeComplexPolynomial ell).eval (-((y:ℂ)*Complex.I))=0 := by
      have h := low_frequency_amplitude_complex_conj ell ((y:ℂ)*Complex.I)
      simpa [hz] using h
    have hw := low_frequency_amplitude_spherical_wronskian ell ((y:ℂ)*Complex.I)
    rw [hz,hneg] at hw
    have hn : (2:ℂ)*(-1:ℂ)^ell*((y:ℂ)*Complex.I)^(2*ell) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
        (pow_ne_zero _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hy) Complex.I_ne_zero))
    exact hn (by simpa using hw.symm)

end RWZ
