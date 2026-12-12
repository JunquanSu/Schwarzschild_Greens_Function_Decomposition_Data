import RWZ.Arc

/-! A genuine integral-kernel Born-step estimate, independent of WKB matching.
Construction/uniqueness of actual RWZ Jost solutions and the infinite resolvent
identification are deliberately separate obligations. -/
namespace RWZ
open Real Complex MeasureTheory Set

/-- Free Green kernel for nonzero k in the appendix's Wronskian convention.
At k=0 totalized division gives a junk value, not a zero-frequency inverse;
physical uses must retain a nonzero-frequency or convergence hypothesis. -/
noncomputable def freeKernel (k : ℂ) (x y : ℝ) : ℂ :=
  Complex.exp (Complex.I*k*|x-y|)/(2*Complex.I*k)

theorem free_kernel_norm (k : ℂ) (x y : ℝ) :
    ‖freeKernel k x y‖ = Real.exp (-k.im*|x-y|)/(2*‖k‖) := by
  unfold freeKernel
  rw [norm_div, Complex.norm_exp]
  simp [norm_mul, Complex.mul_re, Complex.mul_im]

/-- The geometric weighted triangle inequality used in every Born iterate. -/
theorem weighted_exponential_triangle {η : ℝ} (hη : 0 ≤ η) (x z y : ℝ) :
    Real.exp (-η*|x-z|)*Real.exp (-η*|z-y|) ≤ Real.exp (-η*|x-y|) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have ht : |x-y| ≤ |x-z|+|z-y| := by
    convert abs_add_le (x-z) (z-y) using 1
    congr 1
    ring
  nlinarith

/-- Pointwise integrable majorant for the actual Born integrand. -/
theorem born_integrand_bound {k : ℂ} {A : ℝ} {V : ℝ → ℝ} {f : ℝ → ℂ}
    (hk : 0 ≤ k.im) (hA : 0 ≤ A) (x y z : ℝ)
    (hf : ‖f z‖ ≤ A*Real.exp (-k.im*|z-y|)) :
    ‖freeKernel k x z * (V z:ℂ) * f z‖ ≤
      (A/(2*‖k‖)*Real.exp (-k.im*|x-y|))*|V z| := by
  rw [norm_mul, norm_mul, free_kernel_norm, Complex.norm_real, Real.norm_eq_abs]
  have hden : 0 ≤ 2*‖k‖ := by positivity
  have h0 : 0 ≤ Real.exp (-k.im*|x-z|)/(2*‖k‖)*|V z| := by positivity
  calc
    _ ≤ (Real.exp (-k.im*|x-z|)/(2*‖k‖)*|V z|)*
        (A*Real.exp (-k.im*|z-y|)) := mul_le_mul_of_nonneg_left hf h0
    _ = (A/(2*‖k‖)*|V z|)*
        (Real.exp (-k.im*|x-z|)*Real.exp (-k.im*|z-y|)) := by ring
    _ ≤ (A/(2*‖k‖)*|V z|)*Real.exp (-k.im*|x-y|) :=
      mul_le_mul_of_nonneg_left (weighted_exponential_triangle hk x z y) (by positivity)
    _ = _ := by ring

/-- A single actual Volterra/resolvent integral step. Assumes measurability and
L1 potential, not the integral conclusion or a WKB/physical matching formula. -/
theorem born_step_bound {k : ℂ} {A : ℝ} {V : ℝ → ℝ} {f : ℝ → ℂ}
    (hk : 0 ≤ k.im) (hA : 0 ≤ A) (x y : ℝ) (hV : Integrable V)
    (hF : AEStronglyMeasurable (fun z => freeKernel k x z*(V z:ℂ)*f z))
    (hf : ∀ z, ‖f z‖ ≤ A*Real.exp (-k.im*|z-y|)) :
    Integrable (fun z => freeKernel k x z*(V z:ℂ)*f z) ∧
    ‖∫ z, freeKernel k x z*(V z:ℂ)*f z‖ ≤
      (A/(2*‖k‖)*Real.exp (-k.im*|x-y|))*(∫ z, |V z|) := by
  let B := A/(2*‖k‖)*Real.exp (-k.im*|x-y|)
  have hmajor : Integrable (fun z => B*|V z|) := hV.abs.const_mul B
  have hb : ∀ z, ‖freeKernel k x z*(V z:ℂ)*f z‖ ≤ B*|V z| :=
    fun z => born_integrand_bound hk hA x y z (hf z)
  have hi : Integrable (fun z => freeKernel k x z*(V z:ℂ)*f z) :=
    hmajor.mono' hF (Filter.Eventually.of_forall hb)
  refine ⟨hi, ?_⟩
  calc
    ‖∫ z, freeKernel k x z*(V z:ℂ)*f z‖ ≤ ∫ z, ‖freeKernel k x z*(V z:ℂ)*f z‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z, B*|V z| := integral_mono hi.norm hmajor hb
    _ = B*(∫ z, |V z|) := integral_const_mul _ _
end RWZ
