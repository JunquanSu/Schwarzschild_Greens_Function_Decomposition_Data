import RWZ.LowFrequencyBranchFirstFarLog

namespace RWZ.LowFrequencyBranchFirst.Far
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology Interval

/-- FTC estimate using the REAL part of the exponential phase, not its
full norm. The latter would lose uniformity on the actual long rays. -/
theorem exp_sub_one_real_bound (z : ℂ) {B : ℝ} (hB : 0 ≤ B) (hz : z.re ≤ B) :
    ‖Complex.exp z-1‖ ≤ Real.exp B*‖z‖ := by
  have hd (t : ℝ) : HasDerivAt (fun a : ℝ => Complex.exp ((a:ℂ)*z))
      (Complex.exp ((t:ℂ)*z)*z) t := by
    simpa using (((hasDerivAt_id (t:ℂ)).mul_const z).cexp).comp_ofReal
  have hc : Continuous (fun t : ℝ => Complex.exp ((t:ℂ)*z)*z) := by fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable 0 1)
  simp only [Complex.ofReal_one,one_mul,Complex.ofReal_zero,zero_mul,Complex.exp_zero] at hi
  rw [←hi]
  have hb (t : ℝ) (ht : t ∈ Ι (0:ℝ) 1) :
      ‖Complex.exp ((t:ℂ)*z)*z‖ ≤ Real.exp B*‖z‖ := by
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
    have hre : ((t:ℂ)*z).re ≤ B := by
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      nlinarith [mul_le_mul_of_nonneg_left hz ht.1.le,mul_le_mul_of_nonneg_right ht.2 hB]
    rw [norm_mul,Complex.norm_exp]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre) (norm_nonneg _)
  simpa only [sub_zero,abs_one,mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hb

/-- Uniform NONZERO-frequency relative reference-phase error on the
two actual NIA rays. It will be consumed in the true-vs-free-path kernel
comparison; it is not a phase-only physical branch-strength proof. -/
theorem actual_relative_phase_difference_bound (A : ℝ) (hA : 0 < A) :
    ∃ L D : ℝ, 0 < L ∧ 0 < D ∧ ∀ σ : ℝ, (σ=1 ∨ σ= -1) → ∀ ν a u : ℝ,
      0 ≤ ν → ν ≤ 1 → 0 ≤ a → a ≤ u →
      ‖Complex.exp ((-2*(ν:ℂ))*(Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ u)-1)-
        Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ a)-1)))-1‖ ≤ D*ν*(L+Real.log (1+u)) := by
  obtain ⟨L,hL,hlog⟩ := actual_relative_log_norm_bound A hA
  obtain ⟨B,hB,hre⟩ := actual_relative_phase_real_bound A hA
  refine ⟨L,4*Real.exp B,hL,by positivity,?_⟩
  intro σ hσ ν a u hν hν1 ha hau
  let z := (-2*(ν:ℂ))*(Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ u)-1)-
    Complex.log (exteriorAnalyticRho (exteriorRayPoint A 0 σ a)-1))
  have hz := exp_sub_one_real_bound z hB (hre σ hσ ν a u hν hν1 ha hau)
  have hn : ‖z‖ ≤ 4*ν*(L+Real.log (1+u)) := by
    dsimp only [z]
    rw [norm_mul]
    have hncoef : ‖-2*(ν:ℂ)‖=2*ν := by
      simp [norm_mul,Real.norm_eq_abs,abs_of_nonneg hν]
    rw [hncoef]
    calc
      _ ≤ (2*ν)*(2*(L+Real.log (1+u))) :=
        mul_le_mul_of_nonneg_left (hlog σ hσ a u ha hau) (by positivity)
      _ = _ := by ring
  exact hz.trans ((mul_le_mul_of_nonneg_left hn (Real.exp_pos B).le).trans_eq (by ring))

end RWZ.LowFrequencyBranchFirst.Far
