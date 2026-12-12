import RWZ.StaticHorizonRecurrence
import Mathlib.Data.Nat.Choose.Basic

namespace RWZ
set_option maxHeartbeats 1500000

/-- Closed integer coefficients for the constructed normalized polynomial.
This removes the recurrence as a prerequisite for evaluating the formula. -/
theorem static_horizon_coeff_choose_prefix (d n : ℕ) (hn : n ≤ d) :
    staticHorizonCoeff d n = (Nat.choose d n:ℝ)*(Nat.choose (d+4+n) n:ℝ) := by
  induction n with
  | zero => simp [staticHorizonCoeff]
  | succ n ih =>
    have hnd : n ≤ d := by omega
    have h1 := congrArg (fun k : ℕ => (k:ℝ)) (Nat.choose_succ_right_eq d n)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hnd] at h1
    have h2N : (d+5+n)*Nat.choose (d+4+n) n = Nat.choose (d+5+n) (n+1)*(n+1) := by
      simpa only [Nat.succ_eq_add_one,show d+4+n+1=d+5+n by omega] using Nat.succ_mul_choose_eq (d+4+n) n
    have h2 : ((d:ℝ)+5+n)*(Nat.choose (d+4+n) n:ℝ) =
        (Nat.choose (d+5+n) (n+1):ℝ)*((n:ℝ)+1) := by exact_mod_cast h2N
    apply mul_left_cancel₀ (show ((n:ℝ)+1)^2 ≠ 0 by positivity)
    rw [static_horizon_coeff_step,ih hnd]
    calc
      _ = ((Nat.choose d n:ℝ)*((d:ℝ)-n))*(((d:ℝ)+5+n)*(Nat.choose (d+4+n) n:ℝ)) := by ring
      _ = ((Nat.choose d (n+1):ℝ)*((n:ℝ)+1))*
          ((Nat.choose (d+5+n) (n+1):ℝ)*((n:ℝ)+1)) := by rw [←h1,h2]
      _ = _ := by push_cast; ring

theorem static_horizon_coeff_choose (d n : ℕ) :
    staticHorizonCoeff d n = (Nat.choose d n:ℝ)*(Nat.choose (d+4+n) n:ℝ) := by
  by_cases hn : n ≤ d
  · exact static_horizon_coeff_choose_prefix d n hn
  · rw [static_horizon_coeff_tail d n (by omega),Nat.choose_eq_zero_of_lt (by omega : d < n)]
    simp

theorem static_horizon_top_coefficient (d : ℕ) :
    staticHorizonCoeff d d = (Nat.choose (2*d+4) d:ℝ) := by
  rw [static_horizon_coeff_choose,Nat.choose_self,Nat.cast_one,one_mul]
  congr 2
  omega

end RWZ
