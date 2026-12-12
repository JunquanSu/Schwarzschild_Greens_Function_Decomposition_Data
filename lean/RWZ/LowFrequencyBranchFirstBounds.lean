import RWZ.LowFrequencyBranchFirstJet

namespace RWZ.LowFrequencyBranchFirst
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

theorem principal_log_linear_bound {r : ℂ} (hr : 2 ≤ ‖r‖) :
    ‖Complex.log (r-1)‖ ≤ (1+Real.pi)*‖r‖ := by
  have hsub : 1 ≤ ‖r-1‖ := by
    have h := norm_sub_norm_le r (1:ℂ)
    norm_num only [norm_one] at h
    linarith
  have hl := exterior_inverse_log_norm hsub
  have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < ‖r-1‖)
  have ht := norm_sub_le r (1:ℂ)
  norm_num only [norm_one] at ht
  nlinarith [Real.pi_pos]

theorem normalized_polynomial_term_bound (n j : ℕ) {r : ℂ}
    (hr : 1 ≤ ‖r‖) (hj : j < n) :
    ‖(r^(j+1)/r^n)/((j+1:ℕ):ℂ)‖ ≤ 1 := by
  have hn : 0 < ‖r‖^n := pow_pos (by linarith) _
  have hp : ‖r‖^(j+1)/‖r‖^n ≤ 1 := (div_le_one₀ hn).mpr
    (pow_le_pow_right₀ hr (by omega))
  have hden : (1:ℝ) ≤ ((j+1:ℕ):ℝ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le j))
  simp only [norm_div,norm_pow,Complex.norm_natCast]
  exact (div_le_one₀ (by positivity : (0:ℝ) < ((j+1:ℕ):ℝ))).mpr (hp.trans hden)

theorem normalized_remainder_bound (n : ℕ) (hn : 1 ≤ n) (a : ℂ) {r : ℂ}
    (hr : 2 ≤ ‖r‖) :
    ‖((∑ j ∈ Finset.range n, r^(j+1)/((j+1:ℕ):ℂ))+
      Complex.log (r-1)-radialPrimitive n a)/r^n‖ ≤
        (n:ℝ)+1+Real.pi+‖radialPrimitive n a‖ := by
  have hr1 : 1 ≤ ‖r‖ := by linarith
  have hpos : 0 < ‖r‖^n := pow_pos (by linarith) _
  have hrpow : ‖r‖ ≤ ‖r‖^n := by simpa using pow_le_pow_right₀ hr1 hn
  have hone : 1 ≤ ‖r‖^n := one_le_pow₀ hr1
  have hpoly : ‖∑ j ∈ Finset.range n, (r^(j+1)/r^n)/((j+1:ℕ):ℂ)‖ ≤ (n:ℝ) := by
    calc
      _ ≤ ∑ j ∈ Finset.range n, ‖(r^(j+1)/r^n)/((j+1:ℕ):ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range n, (1:ℝ) := Finset.sum_le_sum (fun j hj =>
        normalized_polynomial_term_bound n j hr1 (Finset.mem_range.mp hj))
      _ = _ := by simp
  have hlog : ‖Complex.log (r-1)/r^n‖ ≤ 1+Real.pi := by
    rw [norm_div,norm_pow]
    apply (div_le_iff₀ hpos).mpr
    exact (principal_log_linear_bound hr).trans
      (mul_le_mul_of_nonneg_left hrpow (by positivity))
  have hc : ‖radialPrimitive n a/r^n‖ ≤ ‖radialPrimitive n a‖ := by
    rw [norm_div,norm_pow]
    apply (div_le_iff₀ hpos).mpr
    exact le_mul_of_one_le_right (norm_nonneg _) hone
  have he : ((∑ j ∈ Finset.range n, r^(j+1)/((j+1:ℕ):ℂ))+
      Complex.log (r-1)-radialPrimitive n a)/r^n =
      (∑ j ∈ Finset.range n, (r^(j+1)/r^n)/((j+1:ℕ):ℂ))+
        Complex.log (r-1)/r^n-radialPrimitive n a/r^n := by
    simp only [sub_div,add_div,Finset.sum_div]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add_right (norm_add_le _ _) _).trans
    (by linarith))

theorem radial_remainder_bound (n : ℕ) (hn : 1 ≤ n) (a : ℂ) {r : ℂ}
    (hr : 2 ≤ ‖r‖) :
    ‖radialRemainder n a r‖ ≤
      ((n:ℝ)+1)*((n:ℝ)+1+Real.pi+‖radialPrimitive n a‖)/‖r‖^2 := by
  have he : radialRemainder n a r = (((n+1:ℕ):ℂ)/r^2)*
      (((∑ j ∈ Finset.range n, r^(j+1)/((j+1:ℕ):ℂ))+
        Complex.log (r-1)-radialPrimitive n a)/r^n) := by
    unfold radialRemainder
    rw [pow_add]
    ring
  rw [he,norm_mul,norm_div,norm_pow,Complex.norm_natCast]
  have hb := normalized_remainder_bound n hn a hr
  push_cast at hb
  push_cast
  calc
    _ ≤ (((n:ℝ)+1)/‖r‖^2)*((n:ℝ)+1+Real.pi+‖radialPrimitive n a‖) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

end RWZ.LowFrequencyBranchFirst
