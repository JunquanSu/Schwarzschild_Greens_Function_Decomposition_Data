import RWZ.OriginFrobenius

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def originCoefficientScale (L : ℝ) (ν : ℂ) : ℝ := 3+2*|L|+‖ν‖^2

theorem origin_coefficient_scale_ge_one (L : ℝ) (ν : ℂ) : 1 ≤ originCoefficientScale L ν := by
  unfold originCoefficientScale
  nlinarith [abs_nonneg L,sq_nonneg ‖ν‖]

private theorem origin_numerator_one_bound (L : ℝ) (n : ℕ) :
    ‖(2:ℂ)*(n:ℂ)^2+9*(n:ℂ)+6-(L:ℂ)‖ ≤
      (2+|L|)*(((n:ℝ)+1)*((n:ℝ)+5)) := by
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hD : 1 ≤ ((n:ℝ)+1)*((n:ℝ)+5) := by nlinarith
  have hp : 0 ≤ 2*(n:ℝ)^2+9*(n:ℝ)+6 := by positivity
  have hpoly : 2*(n:ℝ)^2+9*(n:ℝ)+6 ≤ 2*(((n:ℝ)+1)*((n:ℝ)+5)) := by nlinarith
  have hL := mul_le_mul_of_nonneg_left hD (abs_nonneg L)
  have he : (2:ℂ)*(n:ℂ)^2+9*(n:ℂ)+6-(L:ℂ) =
      ((2*(n:ℝ)^2+9*(n:ℝ)+6-L:ℝ):ℂ) := by push_cast; rfl
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  have ha := abs_sub_le (2*(n:ℝ)^2+9*(n:ℝ)+6) 0 L
  simp only [sub_zero,zero_sub,abs_neg,abs_of_nonneg hp] at ha
  nlinarith

private theorem origin_numerator_two_bound (L : ℝ) (n : ℕ) :
    ‖((n:ℂ)+1)*((n:ℂ)+2)-(L:ℂ)‖ ≤
      (1+|L|)*(((n:ℝ)+1)*((n:ℝ)+5)) := by
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hD : 1 ≤ ((n:ℝ)+1)*((n:ℝ)+5) := by nlinarith
  have hp : 0 ≤ ((n:ℝ)+1)*((n:ℝ)+2) := by positivity
  have hpoly : ((n:ℝ)+1)*((n:ℝ)+2) ≤ ((n:ℝ)+1)*((n:ℝ)+5) := by nlinarith
  have hL := mul_le_mul_of_nonneg_left hD (abs_nonneg L)
  have he : ((n:ℂ)+1)*((n:ℂ)+2)-(L:ℂ) =
      ((((n:ℝ)+1)*((n:ℝ)+2)-L:ℝ):ℂ) := by push_cast; rfl
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  have ha := abs_sub_le (((n:ℝ)+1)*((n:ℝ)+2)) 0 L
  simp only [sub_zero,zero_sub,abs_neg,abs_of_nonneg hp] at ha
  nlinarith

theorem origin_regular_coeff_bound (L : ℝ) (ν : ℂ) (n : ℕ) :
    ‖originRegularCoeff L ν n‖ ≤ (originCoefficientScale L ν)^n := by
  let K := originCoefficientScale L ν
  have hK : 1 ≤ K := origin_coefficient_scale_ge_one L ν
  have hK0 : 0 ≤ K := by linarith
  change ‖originRegularCoeff L ν n‖ ≤ K^n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [origin_regular_coeff_zero]
    | succ m =>
      let D : ℝ := ((m:ℝ)+1)*((m:ℝ)+5)
      have hD : 1 ≤ D := by dsimp [D]; nlinarith [show 0 ≤ (m:ℝ) from Nat.cast_nonneg m]
      have hD0 : 0 < D := by linarith
      have hb (k : ℕ) (hk : k ≤ m) : ‖originRegularCoeff L ν k‖ ≤ K^m :=
        (ih k (by omega)).trans (pow_le_pow_right₀ hK hk)
      have hA : ‖((2:ℂ)*(m:ℂ)^2+9*(m:ℂ)+6-(L:ℂ))*originRegularCoeff L ν m‖ ≤
          ((2+|L|)*D)*K^m := by
        rw [norm_mul]
        exact mul_le_mul (origin_numerator_one_bound L m) (hb m le_rfl)
          (norm_nonneg _) (by dsimp [D]; positivity)
      have hB : ‖(if 1 ≤ m then (((m:ℂ)+1)*((m:ℂ)+2)-(L:ℂ))*originRegularCoeff L ν (m-1) else 0)‖ ≤
          ((1+|L|)*D)*K^m := by
        split_ifs
        · rw [norm_mul]
          exact mul_le_mul (origin_numerator_two_bound L m) (hb (m-1) (by omega))
            (norm_nonneg _) (by dsimp [D]; positivity)
        · rw [norm_zero]
          positivity
      have hC : ‖(if 3 ≤ m then ν^2*originRegularCoeff L ν (m-3) else 0)‖ ≤
          (‖ν‖^2*D)*K^m := by
        split_ifs
        · rw [norm_mul,norm_pow]
          calc
            _ ≤ ‖ν‖^2*K^m := mul_le_mul_of_nonneg_left (hb (m-3) (by omega)) (sq_nonneg _)
            _ ≤ _ := by
              have h := mul_le_mul_of_nonneg_left hD (sq_nonneg ‖ν‖)
              simpa only [mul_one] using mul_le_mul_of_nonneg_right h (pow_nonneg hK0 m)
        · rw [norm_zero]
          positivity
      rw [origin_regular_coeff_step,norm_div]
      have he : ((m:ℂ)+1)*((m:ℂ)+5) = (D:ℂ) := by dsimp [D]; push_cast; rfl
      rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hD0]
      apply (div_le_iff₀ hD0).2
      calc
        _ ≤ (‖((2:ℂ)*(m:ℂ)^2+9*(m:ℂ)+6-(L:ℂ))*originRegularCoeff L ν m‖+
            ‖(if 1 ≤ m then (((m:ℂ)+1)*((m:ℂ)+2)-(L:ℂ))*originRegularCoeff L ν (m-1) else 0)‖)+
            ‖(if 3 ≤ m then ν^2*originRegularCoeff L ν (m-3) else 0)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ ≤ (((2+|L|)*D)*K^m+((1+|L|)*D)*K^m)+(‖ν‖^2*D)*K^m :=
          add_le_add (add_le_add hA hB) hC
        _ = K^(m+1)*D := by dsimp [K,originCoefficientScale]; rw [pow_succ]; ring

end RWZ
