import RWZ.OriginFrobeniusEuler

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

private def originShift (c : ℕ → ℂ) (k n : ℕ) : ℂ :=
  if k ≤ n then c (n-k) else 0

private theorem origin_shift_hasSum (c : ℕ → ℂ) (k : ℕ) (ρ : ℂ) (v : ℂ)
    (hc : HasSum (fun n => c n*ρ^n) v) :
    HasSum (fun n => originShift c k n*ρ^n) (ρ^k*v) := by
  have he : (fun n => originShift c k (n+k)*ρ^(n+k)) =
      (fun n => ρ^k*(c n*ρ^n)) := by
    funext n
    rw [originShift,if_pos (by omega),Nat.add_sub_cancel_right,pow_add]
    ring
  have ht : HasSum (fun n => originShift c k (n+k)*ρ^(n+k)) (ρ^k*v) := by
    rw [he]
    exact hc.mul_left (ρ^k)
  have hh := HasSum.sum_range_add (f := fun n => originShift c k n*ρ^n) (k := k) ht
  have hz : (∑ n ∈ Finset.range k, originShift c k n*ρ^n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp [originShift, not_le.mpr (Finset.mem_range.mp hn)]
  simpa only [hz,zero_add] using hh

private noncomputable def originEquationCoeff (L : ℝ) (ν : ℂ) (n : ℕ) : ℂ :=
  originShift (fun n => (n:ℂ)^2*originRegularCoeff L ν n) 0 n+
    4*originShift (fun n => (n:ℂ)*originRegularCoeff L ν n) 0 n-
    2*originShift (fun n => (n:ℂ)^2*originRegularCoeff L ν n) 1 n-
    9*originShift (fun n => (n:ℂ)*originRegularCoeff L ν n) 1 n-
    (6-(L:ℂ))*originShift (originRegularCoeff L ν) 1 n+
    originShift (fun n => (n:ℂ)^2*originRegularCoeff L ν n) 2 n+
    5*originShift (fun n => (n:ℂ)*originRegularCoeff L ν n) 2 n+
    (6-(L:ℂ))*originShift (originRegularCoeff L ν) 2 n-
    ν^2*originShift (originRegularCoeff L ν) 4 n

private theorem origin_equation_coeff_zero (L : ℝ) (ν : ℂ) (m : ℕ) :
    originEquationCoeff L ν m = 0 := by
  cases m with
  | zero => simp [originEquationCoeff,originShift]
  | succ n =>
    by_cases hn : 3 ≤ n
    · have hd1 : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : (n:ℤ)+1 ≠ 0)
      have hd5 : (n:ℂ)+5 ≠ 0 := by exact_mod_cast (by omega : (n:ℤ)+5 ≠ 0)
      have hh := (eq_div_iff (mul_ne_zero hd1 hd5)).mp (origin_regular_coeff_step L ν n)
      simp only [if_pos (show 1 ≤ n by omega),if_pos hn] at hh
      simp only [originEquationCoeff,originShift,Nat.zero_le,if_true,Nat.sub_zero,
        if_pos (show 1 ≤ n+1 by omega),if_pos (show 2 ≤ n+1 by omega),
        if_pos (show 4 ≤ n+1 by omega),Nat.add_sub_cancel,
        show n+1-2=n-1 by omega,show n+1-4=n-3 by omega,
        Nat.cast_add,Nat.cast_one,Nat.cast_sub (show 1 ≤ n by omega)]
      linear_combination hh
    · have hn' : n ≤ 2 := by omega
      interval_cases n <;>
        norm_num [originEquationCoeff,originShift,originRegularCoeff] <;> ring

theorem origin_regular_euler_equation (L : ℝ) (ν ρ : ℂ)
    (hρ : originCoefficientScale L ν*‖ρ‖ < 1) :
    (ρ-1)^2*originEulerSum L ν 2 ρ+
      (ρ-1)*(5*ρ-4)*originEulerSum L ν 1 ρ+
      ((6-(L:ℂ))*ρ*(ρ-1)-ν^2*ρ^4)*originRegularSum L ν ρ = 0 := by
  have h0 := (origin_regular_sum_summable L ν ρ hρ).of_norm.hasSum
  have h1 : HasSum (fun n : ℕ => (n:ℂ)*originRegularCoeff L ν n*ρ^n)
      (originEulerSum L ν 1 ρ) := by
    simpa only [originEulerSum,pow_one] using (origin_regular_weighted_summable L ν 1 ρ hρ).of_norm.hasSum
  have h2 := (origin_regular_weighted_summable L ν 2 ρ hρ).of_norm.hasSum
  have hs := ((((((((origin_shift_hasSum _ 0 ρ _ h2).add
      ((origin_shift_hasSum _ 0 ρ _ h1).mul_left 4)).sub
      ((origin_shift_hasSum _ 1 ρ _ h2).mul_left 2)).sub
      ((origin_shift_hasSum _ 1 ρ _ h1).mul_left 9)).sub
      ((origin_shift_hasSum _ 1 ρ _ h0).mul_left (6-(L:ℂ)))).add
      (origin_shift_hasSum _ 2 ρ _ h2)).add
      ((origin_shift_hasSum _ 2 ρ _ h1).mul_left 5)).add
      ((origin_shift_hasSum _ 2 ρ _ h0).mul_left (6-(L:ℂ)))).sub
      ((origin_shift_hasSum _ 4 ρ _ h0).mul_left (ν^2))
  have hz : (fun n => originEquationCoeff L ν n*ρ^n) = (fun _ : ℕ => (0:ℂ)) := by
    funext n
    rw [origin_equation_coeff_zero,zero_mul]
  have hs' : HasSum (fun n => originEquationCoeff L ν n*ρ^n)
      ((ρ-1)^2*originEulerSum L ν 2 ρ+
      (ρ-1)*(5*ρ-4)*originEulerSum L ν 1 ρ+
      ((6-(L:ℂ))*ρ*(ρ-1)-ν^2*ρ^4)*originRegularSum L ν ρ) := by
    convert hs using 1
    · funext n; unfold originEquationCoeff; ring
    · dsimp only [originRegularSum,originEulerSum]
      ring
  rw [hz] at hs'
  exact hs'.unique (hasSum_zero)

end RWZ
