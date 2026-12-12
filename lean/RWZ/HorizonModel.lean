import RWZ.HorizonSqrt
import Mathlib.Data.Real.Pi.Wallis

namespace RWZ
open Real Nat

/-- Central factorial coefficient, exactly binomial(2n,n)/4^n. -/
noncomputable def centralFactor (n : ℕ) : ℝ :=
  ((2*n).factorial:ℝ)/((n.factorial:ℝ)^2*(4:ℝ)^n)

theorem central_factor_pos (n : ℕ) : 0 < centralFactor n := by
  unfold centralFactor
  positivity

/-- Exact bridge from the finite factorial input to mathlib's Wallis product. -/
theorem central_wallis_identity (n : ℕ) :
    Real.Wallis.W n*(centralFactor n)^2*(2*(n:ℝ)+1) = 1 := by
  rw [Real.Wallis.W_eq_factorial_ratio]
  unfold centralFactor
  have hp : (2:ℝ)^(4*n) = ((4:ℝ)^n)^2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,←pow_mul,←pow_mul]
    congr 1
    omega
  rw [hp]
  have hf : (n.factorial:ℝ) ≠ 0 := by positivity
  have hf' : ((2*n).factorial:ℝ) ≠ 0 := by positivity
  have hpow : (4:ℝ)^n ≠ 0 := by positivity
  have hn : 2*(n:ℝ)+1 ≠ 0 := by positivity
  push_cast
  field_simp
  <;> ring

/-- Quantitative finite Wallis bounds for the exact model's factorial input.
These avoid assuming a Stirling error or differentiating an asymptotic formula. -/
theorem central_factor_bounds (n : ℕ) :
    2/(π*(2*(n:ℝ)+1)) ≤ (centralFactor n)^2 ∧
    (centralFactor n)^2 ≤ 4*((n:ℝ)+1)/(π*(2*(n:ℝ)+1)^2) := by
  let c := (centralFactor n)^2
  let w := Real.Wallis.W n
  have hc : 0 ≤ c := sq_nonneg _
  have hn : 0 < 2*(n:ℝ)+1 := by positivity
  have hn' : 0 < (n:ℝ)+1 := by positivity
  have hid : w*c*(2*(n:ℝ)+1) = 1 := central_wallis_identity n
  have hupper : w ≤ π/2 := Real.Wallis.W_le n
  have hlower : π*(2*(n:ℝ)+1)/(4*((n:ℝ)+1)) ≤ w := by
    calc
      _ = ((2*(n:ℝ)+1)/(2*(n:ℝ)+2))*(π/2) := by field_simp; ring
      _ ≤ _ := Real.Wallis.le_W n
  change 2/(π*(2*(n:ℝ)+1)) ≤ c ∧ c ≤ 4*((n:ℝ)+1)/(π*(2*(n:ℝ)+1)^2)
  constructor
  · apply (div_le_iff₀ (mul_pos pi_pos hn)).mpr
    have hm := mul_le_mul_of_nonneg_right hupper (mul_nonneg hc hn.le)
    nlinarith
  · apply (le_div_iff₀ (mul_pos pi_pos (sq_pos_of_pos hn))).mpr
    have hl := (div_le_iff₀ (show 0 < 4*((n:ℝ)+1) by positivity)).mp hlower
    have hm := mul_le_mul_of_nonneg_right hl (mul_nonneg hc hn.le)
    have he : w*(4*((n:ℝ)+1))*(c*(2*(n:ℝ)+1)) = 4*((n:ℝ)+1) := by
      calc
        _ = (4*((n:ℝ)+1))*(w*c*(2*(n:ℝ)+1)) := by ring
        _ = _ := by rw [hid]; ring
    nlinarith

/-- Exact finite factorial model from H8 equation (13), Zerilli sign. -/
noncomputable def horizonModelZ (n : ℕ) : ℝ := -(n:ℝ)/2*(centralFactor n)^2

/-- The model has a uniform O(1/n) remainder with an explicit constant. -/
theorem horizon_model_z_error (n : ℕ) (hn : 1 ≤ n) :
    |horizonModelZ n+1/(2*π)| ≤ 1/(2*π*(2*(n:ℝ)+1)) := by
  have hb := central_factor_bounds n
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd : 0 < π*(2*(n:ℝ)+1) := by positivity
  have hd' : 0 < π*(2*(n:ℝ)+1)^2 := by positivity
  let t := (n:ℝ)/2*(centralFactor n)^2
  have hlo : (n:ℝ)/(π*(2*(n:ℝ)+1)) ≤ t := by
    have hh := mul_le_mul_of_nonneg_left hb.1 (show 0 ≤ (n:ℝ)/2 by positivity)
    convert hh using 1 <;> dsimp [t] <;> ring
  have hup : t ≤ 1/(2*π) := by
    calc
      t ≤ ((n:ℝ)/2)*(4*((n:ℝ)+1)/(π*(2*(n:ℝ)+1)^2)) :=
        mul_le_mul_of_nonneg_left hb.2 (by positivity)
      _ = (2*(n:ℝ)*((n:ℝ)+1))/(π*(2*(n:ℝ)+1)^2) := by ring
      _ ≤ 1/(2*π) := by
        apply (div_le_div_iff₀ hd' (by positivity : 0 < 2*π)).mpr
        nlinarith [pi_pos]
  have he : horizonModelZ n+1/(2*π) = 1/(2*π)-t := by dsimp [horizonModelZ,t]; ring
  rw [he,abs_of_nonneg (sub_nonneg.mpr hup)]
  calc
    1/(2*π)-t ≤ 1/(2*π)-(n:ℝ)/(π*(2*(n:ℝ)+1)) := sub_le_sub_left hlo _
    _ = _ := by field_simp; ring
/-- Exact finite-factorial RW comparison model from the source supplement. -/
noncomputable def horizonModelRW (n : ℕ) : ℝ :=
  (((n:ℝ)^2-1/4)/(2*(n:ℝ)))*(centralFactor (n-1))^2

/-- Uniform O(1/n) model remainder, obtained from finite Wallis inequalities. -/
theorem horizon_model_rw_error (m : ℕ) :
    |horizonModelRW (m+1)-1/(2*π)| ≤ 1/(π*(2*(m:ℝ)+1)) := by
  let a := (((m:ℝ)+1)^2-1/4)/(2*((m:ℝ)+1))
  have hm0 : 0 ≤ (m:ℝ) := Nat.cast_nonneg m
  have ha : 0 ≤ a := by dsimp [a]; apply div_nonneg <;> nlinarith
  have hb := central_factor_bounds m
  have hlo : (2*(m:ℝ)+3)/(4*π*((m:ℝ)+1)) ≤ a*(centralFactor m)^2 := by
    have hh := mul_le_mul_of_nonneg_left hb.1 ha
    convert hh using 1 <;> dsimp [a] <;> field_simp <;> ring
  have hup : a*(centralFactor m)^2 ≤ (2*(m:ℝ)+3)/(2*π*(2*(m:ℝ)+1)) := by
    have hh := mul_le_mul_of_nonneg_left hb.2 ha
    convert hh using 1 <;> dsimp [a] <;> field_simp <;> ring
  have hlo' : 1/(2*π) ≤ (2*(m:ℝ)+3)/(4*π*((m:ℝ)+1)) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2*π) (by positivity : 0 < 4*π*((m:ℝ)+1))).mpr
    nlinarith [pi_pos]
  have he : horizonModelRW (m+1) = a*(centralFactor m)^2 := by
    simp [horizonModelRW,a,Nat.cast_add,Nat.cast_one]
  rw [he,abs_of_nonneg (sub_nonneg.mpr (hlo'.trans hlo))]
  calc
    _ ≤ (2*(m:ℝ)+3)/(2*π*(2*(m:ℝ)+1))-1/(2*π) := sub_le_sub_right hup _
    _ = _ := by field_simp; ring
end RWZ
