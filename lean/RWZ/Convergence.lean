import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace RWZ
open Real Set MeasureTheory Filter
open scoped Topology

/-- Generic strict-gap QNM/horizon convergence engine. The majorant is a premise,
not the asserted summability. No physical spectrum or Jost bound is assumed silently. -/
theorem exponential_series (δ : ℝ) (hδ : 0 < δ) :
    Summable (fun n : ℕ => exp (-δ*(n:ℝ))) := by
  simpa only [mul_comm (-δ)] using Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos hδ)

theorem summable_of_exponential_bound {z : ℕ → ℂ} {δ C : ℝ}
    (hδ : 0 < δ) (hbound : ∀ n, ‖z n‖ ≤ C*exp (-δ*(n:ℝ))) :
    Summable z := by
  apply Summable.of_norm_bounded _ ((exponential_series δ hδ).mul_left C) hbound

/-- UV integral version; Sigma is any fixed finite lower cutoff. -/
theorem exponential_integrable (δ cutoff : ℝ) (hδ : 0 < δ) :
    IntegrableOn (fun ν : ℝ => exp (-δ*ν)) (Ioi cutoff) :=
  integrableOn_exp_mul_Ioi (by linarith) cutoff

theorem integrable_of_exponential_bound {f : ℝ → ℂ} {δ C cutoff : ℝ}
    (hδ : 0 < δ) (hf : AEStronglyMeasurable f (volume.restrict (Ioi cutoff)))
    (hb : ∀ ν ∈ Ioi cutoff, ‖f ν‖ ≤ C*exp (-δ*ν)) :
    IntegrableOn f (Ioi cutoff) := by
  apply ((exponential_integrable δ cutoff hδ).const_mul C).mono' hf
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ν hν
  exact hb ν hν

/-- The leading NIA/PIA strict-gap engine does not license zero gap. -/
theorem no_zero_gap_geometric : ¬ Summable (fun n : ℕ => exp (-(0:ℝ)*(n:ℝ))) := by
  simpa using (Real.summable_exp_nat_mul_iff (a := 0)).not.mpr (by norm_num)

/-- Exact pointwise subexponential suppression: a useful conditional step,
with a loss bound rather than the desired conclusion as premise. -/
theorem damping_with_loss (δ R loss : ℝ) (h : loss ≤ δ*R/2) :
    exp (-δ*R+loss) ≤ exp (-(δ/2)*R) := by
  apply exp_le_exp.mpr
  linarith

/-- Real parts of purely imaginary leading terms leave only the remainder. -/
theorem paired_imaginary_cancellation (b : ℝ) (e : ℂ) :
    |2*((Complex.I*b+e).re)| ≤ 2*‖e‖ := by
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
    Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_self, zero_add]
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm e) (by norm_num)
end RWZ
