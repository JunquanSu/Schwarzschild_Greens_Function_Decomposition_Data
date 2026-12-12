import RWZ.SphericalSheetSeparationPolynomial
import RWZ.LowFrequencyAmplitudeReference
import RWZ.ExteriorInverseBranch
import Mathlib.Analysis.RCLike.Lemmas

/-!
Actual spherical-reference lower bound on the actual inverse Log sheet.
Only frozen v2 polynomial/reference and exterior inverse are imported.
The short private imaginary-axis argument replays the exact polynomial
Wronskian method read in the active peer Imaginary source; no active v3
module is imported or edited, and no independent-human-review claim is made.
-/
namespace RWZ
open Polynomial Complex Filter
open scoped Topology ComplexConjugate

private theorem spherical_raise (ell : ℕ) (z : ℂ) :
    (lowFrequencyAmplitudeComplexPolynomial (ell+1)).eval z =
      (z+2*(ell:ℂ)+1)*(lowFrequencyAmplitudeComplexPolynomial ell).eval z-
        z*(lowFrequencyAmplitudeComplexPolynomial ell).derivative.eval z := by
  simp [lowFrequencyAmplitudeComplexPolynomial,lowFrequencyAmplitudePolynomial,
    lowFrequencyAmplitudeRaise,←derivative_map]
  ring_nf; simp

private theorem spherical_raise_first (ell : ℕ) (z : ℂ) :
    (lowFrequencyAmplitudeComplexPolynomial (ell+1)).derivative.eval z =
      (lowFrequencyAmplitudeComplexPolynomial ell).eval z+
        (z+2*(ell:ℂ))*(lowFrequencyAmplitudeComplexPolynomial ell).derivative.eval z-
          z*(lowFrequencyAmplitudeComplexPolynomial ell).derivative.derivative.eval z := by
  simp [lowFrequencyAmplitudeComplexPolynomial,lowFrequencyAmplitudePolynomial,
    lowFrequencyAmplitudeRaise,←derivative_map,derivative_sub,derivative_mul,derivative_add]
  ring

private theorem spherical_wronskian (ell : ℕ) (z : ℂ) :
    2*(lowFrequencyAmplitudeComplexPolynomial ell).eval z*(lowFrequencyAmplitudeComplexPolynomial ell).eval (-z)-
      (lowFrequencyAmplitudeComplexPolynomial ell).eval z*(lowFrequencyAmplitudeComplexPolynomial ell).derivative.eval (-z)-
        (lowFrequencyAmplitudeComplexPolynomial ell).eval (-z)*(lowFrequencyAmplitudeComplexPolynomial ell).derivative.eval z =
      2*(-1:ℂ)^ell*z^(2*ell) := by
  induction ell with
  | zero => norm_num [lowFrequencyAmplitudeComplexPolynomial,lowFrequencyAmplitudePolynomial]
  | succ ell ih =>
    have hp := low_frequency_amplitude_complex_ode ell z
    have hm := low_frequency_amplitude_complex_ode ell (-z)
    rw [spherical_raise,spherical_raise,spherical_raise_first,spherical_raise_first]
    have hn : 2*(ell+1)=2*ell+2 := by omega
    rw [hn,pow_add,pow_succ]
    linear_combination
      ((-z+2*(ell:ℂ)+1)*(lowFrequencyAmplitudeComplexPolynomial ell).eval (-z)+
        z*(lowFrequencyAmplitudeComplexPolynomial ell).derivative.eval (-z))*hp+
      ((z+2*(ell:ℂ)+1)*(lowFrequencyAmplitudeComplexPolynomial ell).eval z-
        z*(lowFrequencyAmplitudeComplexPolynomial ell).derivative.eval z)*hm-z^2*ih

private theorem spherical_no_imaginary_root (ell : ℕ) (y : ℝ) :
    (lowFrequencyAmplitudeComplexPolynomial ell).eval ((y:ℂ)*Complex.I) ≠ 0 := by
  by_cases hy : y=0
  · subst y
    simp only [Complex.ofReal_zero,zero_mul,low_frequency_amplitude_complex_zero]
    unfold lowFrequencyActualUPConstant
    exact_mod_cast (Nat.doubleFactorial_pos (2*ell-1)).ne'
  · intro hz
    have hc : (lowFrequencyAmplitudeComplexPolynomial ell).eval (conj ((y:ℂ)*Complex.I)) =
        conj ((lowFrequencyAmplitudeComplexPolynomial ell).eval ((y:ℂ)*Complex.I)) := by
      simpa [lowFrequencyAmplitudeComplexPolynomial,←aeval_def] using
        (Polynomial.aeval_conj (lowFrequencyAmplitudePolynomial ell) ((y:ℂ)*Complex.I))
    have hneg : (lowFrequencyAmplitudeComplexPolynomial ell).eval (-((y:ℂ)*Complex.I))=0 := by
      simpa [hz] using hc
    have hw := spherical_wronskian ell ((y:ℂ)*Complex.I)
    rw [hz,hneg] at hw
    have hn : (2:ℂ)*(-1:ℂ)^ell*((y:ℂ)*Complex.I)^(2*ell) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
        (pow_ne_zero _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hy) Complex.I_ne_zero))
    exact hn (by simpa using hw.symm)

/-- Actual inverse relation discharges the geometric constraint, including
the norm/log scaling and its -nu log(nu) term. -/
theorem spherical_sheet_actual_constraint {ν : ℝ} (hν : 0 < ν)
    {Z : ℂ} (hZ : Z ∈ exteriorAnalyticDomain) :
    sphericalSheetConstraint Z.re ν (-(ν:ℂ)*exteriorAnalyticRho Z) := by
  let r := exteriorAnalyticRho Z
  have hi := exterior_analytic_inverse Z hZ
  have hr1 : r-1 ≠ 0 := Complex.slitPlane_ne_zero hi.1
  have he := congrArg Complex.re hi.2
  simp only [exteriorComplexTortoise,Complex.add_re,Complex.log_re] at he
  change r.re+Real.log ‖r-1‖=Z.re at he
  have hn : ‖-(ν:ℂ)*r+(ν:ℂ)‖=ν*‖r-1‖ := by
    calc
      _ = ‖-(ν:ℂ)*(r-1)‖ := by congr 1; ring
      _ = _ := by simp [norm_mul,Real.norm_eq_abs,abs_of_pos hν]
  unfold sphericalSheetConstraint
  change (-(ν:ℂ)*r).re = _
  rw [hn,Real.log_mul hν.ne' (norm_ne_zero_iff.mpr hr1)]
  simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
    neg_zero,zero_mul,sub_zero]
  linear_combination -ν*he

/-- Uniform actual denominator estimate on EVERY point of a fixed-real-part
inverse Log sheet for all sufficiently small positive nu. No root distance,
reference bound, matching or Jost estimate is a premise. -/
theorem spherical_sheet_actual_polynomial_lower (ell : ℕ) (A : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ Z : ℂ, Z ∈ exteriorAnalyticDomain → Z.re=A →
        c*(1+‖-(ν:ℂ)*exteriorAnalyticRho Z‖)^ell ≤
          ‖(lowFrequencyAmplitudeComplexPolynomial ell).eval (-(ν:ℂ)*exteriorAnalyticRho Z)‖ := by
  have hp : (lowFrequencyAmplitudeComplexPolynomial ell).Monic :=
    (low_frequency_amplitude_polynomial_monic ell).map _
  have hd : (lowFrequencyAmplitudeComplexPolynomial ell).natDegree=ell := by
    simpa [lowFrequencyAmplitudeComplexPolynomial] using low_frequency_amplitude_polynomial_degree ell
  obtain ⟨c,hc,he⟩ := spherical_sheet_polynomial_lower A
    (lowFrequencyAmplitudeComplexPolynomial ell) hp (spherical_no_imaginary_root ell)
  refine ⟨c,hc,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with ν hν hν0 Z hZ hA
  have hg := spherical_sheet_actual_constraint hν0 hZ
  rw [hA] at hg
  simpa only [hd] using hν (-(ν:ℂ)*exteriorAnalyticRho Z) hg

end RWZ
