import RWZ.PhysicalOriginFrequencyAnalytic

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem physical_origin_frequency_regular_error (L : ℝ) (ν0 ζ ρ : ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hζ : ζ ∈ closedBall ν0 (A+1))
    (hρ : physicalOriginFrequencyScale L ν0 A*‖ρ‖ < 1) :
    ‖originRegularSum L ζ ρ-1‖ ≤
      (physicalOriginFrequencyScale L ν0 A*‖ρ‖)/(1-physicalOriginFrequencyScale L ν0 A*‖ρ‖) := by
  let M := physicalOriginFrequencyScale L ν0 A
  let q := M*‖ρ‖
  have hM : 0 ≤ M := by linarith [physical_origin_frequency_scale_ge_one L ν0 A]
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := hρ
  have hc : originCoefficientScale L ζ*‖ρ‖ < 1 :=
    (mul_le_mul_of_nonneg_right (physical_origin_frequency_scale_bound L ν0 ζ A hA hζ)
      (norm_nonneg ρ)).trans_lt hρ
  have hG : HasSum (fun n : ℕ => originRegularCoeff L ζ n*ρ^n) (originRegularSum L ζ ρ) :=
    (origin_regular_sum_summable L ζ ρ hc).of_norm.hasSum
  have hT : HasSum (fun n : ℕ => originRegularCoeff L ζ (n+1)*ρ^(n+1))
      (originRegularSum L ζ ρ-1) := by
    simpa only [Finset.sum_range_one,origin_regular_coeff_zero,pow_zero,mul_one] using
      (hasSum_nat_add_iff' (f:=fun n : ℕ => originRegularCoeff L ζ n*ρ^n) 1).mpr hG
  have hgeom : HasSum (fun n : ℕ => q^(n+1)) (q/(1-q)) := by
    have hh := (hasSum_geometric_of_norm_lt_one
      (show ‖q‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg hq0])).mul_left q
    simpa only [pow_succ,mul_comm,div_eq_mul_inv] using hh
  have hb (n : ℕ) : ‖originRegularCoeff L ζ (n+1)*ρ^(n+1)‖ ≤ q^(n+1) := by
    rw [norm_mul,norm_pow]
    calc
      _ ≤ M^(n+1)*‖ρ‖^(n+1) := mul_le_mul_of_nonneg_right
        (physical_origin_frequency_coefficient_bound L ν0 ζ A hA hζ (n+1)) (by positivity)
      _ = _ := by rw [←mul_pow]
  have hn := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hb hgeom.summable
  calc
    _ = ‖∑' n : ℕ, originRegularCoeff L ζ (n+1)*ρ^(n+1)‖ := congrArg norm hT.tsum_eq.symm
    _ ≤ ∑' n : ℕ, ‖originRegularCoeff L ζ (n+1)*ρ^(n+1)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, q^(n+1) := hn.tsum_le_tsum hb hgeom.summable
    _ = _ := hgeom.tsum_eq

/-- Uniform nonvanishing is DERIVED near the origin; a global zero-free
physical solution estimate is not an assumption. -/
theorem physical_origin_frequency_regular_nonzero (L : ℝ) (ν0 ζ ρ : ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hζ : ζ ∈ closedBall ν0 (A+1))
    (hρ : physicalOriginFrequencyScale L ν0 A*‖ρ‖ < 1/4) :
    1/2 < ‖originRegularSum L ζ ρ‖ ∧ originRegularSum L ζ ρ ≠ 0 := by
  have hb := physical_origin_frequency_regular_error L ν0 ζ ρ A hA hζ (by linarith)
  have hh : ‖originRegularSum L ζ ρ-1‖ < 1/2 := by
    apply hb.trans_lt
    apply (div_lt_iff₀ (by linarith : 0 < 1-physicalOriginFrequencyScale L ν0 A*‖ρ‖)).mpr
    linarith
  have hr := norm_sub_norm_le (1:ℂ) (originRegularSum L ζ ρ)
  rw [norm_one,norm_sub_rev] at hr
  have hn : 1/2 < ‖originRegularSum L ζ ρ‖ := by linarith
  exact ⟨hn,norm_pos_iff.mp (by linarith)⟩

theorem physical_origin_frequency_factor_analytic (L : ℝ) (ν0 ρ : ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hρ : physicalOriginFrequencyScale L ν0 A*‖ρ‖ < 1/4) :
    AnalyticOnNhd ℂ (fun ζ => originSingularFactor L ζ ρ) (closedBall ν0 A) := by
  have hM := physical_origin_frequency_scale_ge_one L ν0 A
  have hr : ‖ρ‖ < 1/4 := by nlinarith [norm_nonneg ρ]
  have hρ1 : ρ-1 ≠ 0 := by intro hh; rw [sub_eq_zero.mp hh,norm_one] at hr; norm_num at hr
  intro ζ hζ
  have hg := physical_origin_frequency_euler L ν0 ρ A hA (by linarith) 0 ζ hζ
  simp only [origin_euler_zero] at hg
  have hn := physical_origin_frequency_regular_nonzero L ν0 ζ ρ A hA
    ((closedBall_subset_closedBall (by linarith : A ≤ A+1)) hζ) hρ
  exact analyticAt_const.div (analyticAt_const.mul (hg.pow 2)) (mul_ne_zero hρ1 (pow_ne_zero 2 hn.2))

theorem physical_origin_frequency_factor_bound (L : ℝ) (ν0 ζ ρ : ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hζ : ζ ∈ closedBall ν0 (A+1))
    (hρ : physicalOriginFrequencyScale L ν0 A*‖ρ‖ < 1/4) :
    ‖originSingularFactor L ζ ρ‖ ≤ 8 := by
  have hn := physical_origin_frequency_regular_nonzero L ν0 ζ ρ A hA hζ hρ
  have hM := physical_origin_frequency_scale_ge_one L ν0 A
  have hr : ‖ρ‖ < 1/4 := by nlinarith [norm_nonneg ρ]
  have h1 : 3/4 < ‖ρ-1‖ := by
    have hh := norm_sub_norm_le (1:ℂ) ρ
    rw [norm_one,norm_sub_rev] at hh
    linarith
  have hg2 : 1/4 ≤ ‖originRegularSum L ζ ρ‖^2 := by nlinarith
  have hD : 1/8 ≤ ‖ρ-1‖*‖originRegularSum L ζ ρ‖^2 := by
    have hh := mul_lt_mul h1 hg2 (by norm_num : (0:ℝ)<1/4) (norm_nonneg (ρ-1))
    linarith
  unfold originSingularFactor
  rw [norm_div,norm_one,norm_mul,norm_pow]
  have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1/8) hD
  norm_num at hh
  simpa only [one_div,mul_inv_rev] using hh

theorem physical_origin_frequency_log_coefficient_derivative (L : ℝ) (ν : ℂ) :
    HasDerivAt (fun ζ => originSingularCoefficient L ζ 4) (ν/8) ν := by
  simp_rw [origin_singular_coefficient_four]
  convert (((hasDerivAt_id ν).pow 2).sub_const (((L:ℂ)*((L:ℂ)-2)/6)^2)).div_const 16 using 1
  simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  ring

end RWZ
