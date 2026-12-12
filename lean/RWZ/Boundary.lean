import RWZ.Convergence
import Mathlib.Analysis.PSeries

namespace RWZ
open Real Filter Finset
open scoped Topology

/-- A power remainder with exponent greater than one is absolutely summable. -/
theorem summable_power_remainder {e : ℕ → ℂ} {C p : ℝ} (hp : 1 < p)
    (he : ∀ n, ‖e n‖ ≤ C / ((n:ℝ)+1)^p) : Summable e := by
  have hs : Summable (fun n : ℕ => 1 / (n:ℝ)^p) := summable_one_div_nat_rpow.mpr hp
  have hs' : Summable (fun n : ℕ => C / ((n:ℝ)+1)^p) := by
    simpa [Nat.cast_add, Nat.cast_one, mul_one_div] using
      ((summable_nat_add_iff 1).mpr hs).mul_left C
  exact Summable.of_norm_bounded _ hs' he

/-- Q1's boundary paired convergence consequence. Leading coefficients can vary
with n; their only used property here is that they are purely imaginary. -/
theorem paired_boundary_summable {b : ℕ → ℝ} {e : ℕ → ℂ} {C p : ℝ}
    (hp : 1 < p) (he : ∀ n, ‖e n‖ ≤ C/((n:ℝ)+1)^p) :
    Summable (fun n => 2*(Complex.I*b n+e n).re) := by
  have hs : Summable e := summable_power_remainder hp he
  have heq : (fun n => 2*(Complex.I*b n+e n).re) = (fun n => 2*(e n).re) := by
    funext n
    simp
  rw [heq]
  exact (Complex.reCLM.summable hs).mul_left 2

/-- The alternating harmonic boundary model has an ordinary ordered limit. -/
theorem alternating_harmonic_converges :
    ∃ l : ℝ, Tendsto (fun n => ∑ i ∈ range n, (-1:ℝ)^i / ((i:ℝ)+1)) atTop (𝓝 l) := by
  have ha : Antitone (fun n : ℕ => (((n:ℝ)+1)⁻¹)) := by
    intro n m hnm
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
  have ht : Tendsto (fun n : ℕ => (((n:ℝ)+1)⁻¹)) atTop (𝓝 0) := by
    have htop : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
      apply tendsto_atTop.2
      intro B
      filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).eventually_ge_atTop B] with n hn
      linarith
    exact tendsto_inv_atTop_zero.comp htop
  simpa [div_eq_mul_inv] using ha.tendsto_alternating_series_of_tendsto_zero ht

/-- Its absolute series diverges. This is the leading alternating model, not a
claim that a physical endpoint expansion is proved. -/
theorem alternating_harmonic_not_absolute :
    ¬ Summable (fun n : ℕ => |(-1:ℝ)^n / ((n:ℝ)+1)|) := by
  have hn : ¬ Summable (fun n : ℕ => 1 / ((n:ℝ)+1)) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).not.mpr Real.not_summable_one_div_natCast
  have heq : (fun n : ℕ => |(-1:ℝ)^n / ((n:ℝ)+1)|) = (fun n : ℕ => 1 / ((n:ℝ)+1)) := by
    funext n
    simp [abs_div, abs_pow, abs_of_pos (show (0:ℝ)<(n:ℝ)+1 by positivity)]
  rw [heq]
  exact hn
end RWZ
