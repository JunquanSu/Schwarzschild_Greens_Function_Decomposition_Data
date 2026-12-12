import RWZ.OriginSingularMonodromy

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem physical_origin_frequency_coefficient_entire (L : ℝ) (n : ℕ) (ν : ℂ) :
    AnalyticAt ℂ (fun ζ => originRegularCoeff L ζ n) ν := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp only [origin_regular_coeff_zero]; exact analyticAt_const
    | succ m =>
      have h0 := ih m (by omega)
      have h1 := ih (m-1) (by omega)
      have h3 := ih (m-3) (by omega)
      have hB : AnalyticAt ℂ (fun ζ => if 1 ≤ m then
          (((m:ℂ)+1)*((m:ℂ)+2)-(L:ℂ))*originRegularCoeff L ζ (m-1) else 0) ν := by
        by_cases hm : 1 ≤ m
        · simp only [if_pos hm]; exact analyticAt_const.mul h1
        · simp only [if_neg hm]; exact analyticAt_const
      have hC : AnalyticAt ℂ (fun ζ => if 3 ≤ m then ζ^2*originRegularCoeff L ζ (m-3) else 0) ν := by
        by_cases hm : 3 ≤ m
        · simp only [if_pos hm]; exact (analyticAt_id.pow 2).mul h3
        · simp only [if_neg hm]; exact analyticAt_const
      have hd1 : (m:ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : (m:ℤ)+1 ≠ 0)
      have hd5 : (m:ℂ)+5 ≠ 0 := by exact_mod_cast (by omega : (m:ℤ)+5 ≠ 0)
      simp_rw [origin_regular_coeff_step]
      exact (((analyticAt_const.mul h0).sub hB).add hC).div analyticAt_const (mul_ne_zero hd1 hd5)

noncomputable def physicalOriginFrequencyScale (L : ℝ) (ν0 : ℂ) (A : ℝ) : ℝ :=
  3+2*|L|+(‖ν0‖+A+1)^2

theorem physical_origin_frequency_scale_ge_one (L : ℝ) (ν0 : ℂ) (A : ℝ) :
    1 ≤ physicalOriginFrequencyScale L ν0 A := by
  unfold physicalOriginFrequencyScale
  nlinarith [abs_nonneg L,sq_nonneg (‖ν0‖+A+1)]

theorem physical_origin_frequency_scale_bound (L : ℝ) (ν0 ζ : ℂ) (A : ℝ) (_hA : 0 ≤ A)
    (hζ : ζ ∈ closedBall ν0 (A+1)) :
    originCoefficientScale L ζ ≤ physicalOriginFrequencyScale L ν0 A := by
  have he : ‖ζ-ν0‖ ≤ A+1 := by simpa only [mem_closedBall,dist_eq_norm] using hζ
  have hnorm : ‖ζ‖ ≤ ‖ν0‖+A+1 := by
    calc
      _ = ‖ζ-ν0+ν0‖ := by rw [sub_add_cancel]
      _ ≤ ‖ζ-ν0‖+‖ν0‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  unfold originCoefficientScale physicalOriginFrequencyScale
  nlinarith [norm_nonneg ζ,norm_nonneg ν0]

theorem physical_origin_frequency_coefficient_bound (L : ℝ) (ν0 ζ : ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hζ : ζ ∈ closedBall ν0 (A+1)) (n : ℕ) :
    ‖originRegularCoeff L ζ n‖ ≤ (physicalOriginFrequencyScale L ν0 A)^n := by
  apply (origin_regular_coeff_bound L ζ n).trans
  exact pow_le_pow_left₀ (by linarith [origin_coefficient_scale_ge_one L ζ])
    (physical_origin_frequency_scale_bound L ν0 ζ A hA hζ) n

end RWZ
