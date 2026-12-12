import RWZ.Horizon
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace RWZ
open Real Finset

/-- The precise kernel inequality whose orientation is crucial in H8 Sec.5. -/
theorem horizon_convolution_kernel (N m l : ℝ)
    (hl : 0 < l) (hlm : l < m) (hmN : m < N) :
    (m-l)/(m*(N-l)) ≤ 1/N := by
  have hm : 0 < m := lt_trans hl hlm
  have hN : 0 < N := lt_trans hm hmN
  have hNl : 0 < N-l := by linarith
  apply (div_le_div_iff₀ (mul_pos hm hNl) hN).mpr
  nlinarith

/-- A direct counterexample to reversing the kernel inequality. -/
theorem horizon_kernel_reverse_false : ¬ (1/(4:ℝ) ≤ (2-1)/((2:ℝ)*(4-1))) := by
  norm_num

/-- Discrete Gronwall, with the prefix sum kept exact. -/
theorem prefix_gronwall {u : ℕ → ℝ} {a b : ℝ} (hb : 0 ≤ b)
    (hu : ∀ n, u n ≤ a+b*∑ i ∈ range n, u i) :
    ∀ n, u n ≤ a*(1+b)^n := by
  have hs : ∀ n, a+b*∑ i ∈ range n, u i ≤ a*(1+b)^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [sum_range_succ,pow_succ]
        have hm := mul_le_mul_of_nonneg_left (hu n) hb
        have hm' := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1+b by linarith)
        nlinarith
  intro n
  exact (hu n).trans (hs n)

/-- An inhomogeneous cumulative estimate used in the H8 stability step. -/
theorem cumulative_forcing_bound {s f : ℕ → ℝ} {r : ℝ}
    (hr : 1 ≤ r) (hf : ∀ n, 0 ≤ f n) (hzero : s 0 = 0)
    (hs : ∀ n, s (n+1) ≤ r*s n+f n) :
    ∀ n, s n ≤ r^n*∑ i ∈ range n, f i := by
  intro n
  induction n with
  | zero => simp [hzero]
  | succ n ih =>
      have hr0 : 0 ≤ r := by linarith
      have hmul := mul_le_mul_of_nonneg_left ih hr0
      have hp : 1 ≤ r^(n+1) := one_le_pow₀ hr
      have hf' := mul_le_mul_of_nonneg_right hp (hf n)
      rw [sum_range_succ,pow_succ] at *
      nlinarith [hs n]

/-- Source (16): an iterated prefix estimate has a uniform exponential bound. -/
theorem horizon_gronwall_exponential {u : ℕ → ℝ} {B N : ℝ}
    (hB : 0 ≤ B) (hN : 0 < N)
    (hu : ∀ n, u n ≤ B+(B/N)*∑ i ∈ range n, u i)
    (n : ℕ) (hn : (n:ℝ) ≤ N) : u n ≤ B*exp B := by
  have hb : 0 ≤ B/N := div_nonneg hB hN.le
  have hfirst := prefix_gronwall hb hu n
  have hbase : 1+B/N ≤ exp (B/N) := by linarith [Real.add_one_le_exp (B/N)]
  have hp : (1+B/N)^n ≤ exp ((B/N)*(n:ℝ)) := by
    rw [mul_comm (B/N),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hbase n
  have hbn : (B/N)*(n:ℝ) ≤ B := by
    apply (div_mul_eq_mul_div _ _ _).le.trans
    apply (div_le_iff₀ hN).mpr
    nlinarith
  exact hfirst.trans ((mul_le_mul_of_nonneg_left hp hB).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hbn) hB))
end RWZ
