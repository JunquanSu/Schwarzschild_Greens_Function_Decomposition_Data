import RWZ.RetardedInverseLine
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace RWZ.RetardedInverse
open Real Complex Set Filter Metric MeasureTheory GreenKernel
open scoped Topology

/-- Finite-band continuity plus a proved quadratic tail gives a global
integrable envelope. This generic lemma is not itself a physical estimate. -/
theorem quadratic_tail_global_majorant {f : ℝ→ℂ} {a c C : ℝ}
    (hf : Continuous f) (ha : 1≤a) (hc : 0<c) (hC : 0≤C)
    (htail : ∀ ξ : ℝ, a≤|ξ| → ‖f ξ‖≤C/(c^2+ξ^2)) :
    ∃ B : ℝ, 0<B ∧ ∀ ξ : ℝ, ‖f ξ‖≤B/(1+ξ^2) := by
  have hw : Continuous (fun ξ : ℝ=>‖f ξ‖*(1+ξ^2)) := by fun_prop
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc (-a) a)).bddAbove_image hw.continuousOn
  let B := max M (max (2*C) 1)
  have hBM : M≤B := le_max_left _ _
  have hBC : 2*C≤B := (le_max_left _ _).trans (le_max_right _ _)
  have hB1 : 1≤B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B,by linarith,?_⟩
  intro ξ
  have hd : 0<1+ξ^2 := by positivity
  by_cases hξ : |ξ|≤a
  · apply (le_div_iff₀ hd).mpr
    exact (hM ⟨ξ,abs_le.mp hξ,rfl⟩).trans hBM
  · have hlarge : a≤|ξ| := (lt_of_not_ge hξ).le
    have habs : 1≤|ξ| := ha.trans hlarge
    have hsq : 1≤ξ^2 := by nlinarith [sq_abs ξ,sq_nonneg (|ξ|-1)]
    have hden : 0<c^2+ξ^2 := by positivity
    calc
      _≤C/(c^2+ξ^2) := htail ξ hlarge
      _≤(2*C)/(1+ξ^2) := by
        apply (div_le_div_iff₀ hden hd).mpr
        nlinarith only [mul_le_mul_of_nonneg_left hsq hC,mul_nonneg hC (sq_nonneg c)]
      _≤B/(1+ξ^2) := div_le_div_of_nonneg_right hBC hd.le

/-- Whole real Bromwich line, actual canonical kernel, no supplied
integrability or error hypothesis. c>0 and the physical ell are the only
frequency/potential inputs. -/
theorem actual_line_remainder_L1 (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (X Y : ℝ) :
    ∃ B : ℝ, 0<B ∧ Integrable (lineRemainder p ell hell c hc X Y) ∧
      ∀ ξ : ℝ, ‖lineRemainder p ell hell c hc X Y ξ‖≤B/(1+ξ^2) := by
  have hQ : 0≤potentialMass (physicalPotential p ell) := integral_nonneg fun x=>abs_nonneg _
  obtain ⟨B,hB,hb⟩ := quadratic_tail_global_majorant
    (actual_line_remainder_continuous p ell hell c hc X Y)
    (show 1≤potentialMass (physicalPotential p ell)+1 by linarith) hc
    (show 0≤potentialMass (physicalPotential p ell)/2 by positivity)
    (actual_line_remainder_bound p ell hell c hc X Y)
  have hi : Integrable (fun ξ : ℝ=>B/(1+ξ^2)) := by
    simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul B
  refine ⟨B,hB,hi.mono'
    (actual_line_remainder_continuous p ell hell c hc X Y).aestronglyMeasurable
      (Eventually.of_forall hb),hb⟩

end RWZ.RetardedInverse
