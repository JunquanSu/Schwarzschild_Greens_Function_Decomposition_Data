import RWZ.OriginFrobeniusBound

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology NNReal ENNReal

noncomputable def originRegularSum (L : ℝ) (ν ρ : ℂ) : ℂ :=
  ∑' n : ℕ, originRegularCoeff L ν n*ρ^n

noncomputable def originEulerSum (L : ℝ) (ν : ℂ) (k : ℕ) (ρ : ℂ) : ℂ :=
  ∑' n : ℕ, (n:ℂ)^k*originRegularCoeff L ν n*ρ^n

theorem origin_regular_weighted_summable (L : ℝ) (ν : ℂ) (k : ℕ) (ρ : ℂ)
    (hρ : originCoefficientScale L ν*‖ρ‖ < 1) :
    Summable (fun n : ℕ => ‖(n:ℂ)^k*originRegularCoeff L ν n*ρ^n‖) := by
  have hK : 0 ≤ originCoefficientScale L ν := (by linarith [origin_coefficient_scale_ge_one L ν])
  have hg := summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖originCoefficientScale L ν*‖ρ‖‖ < 1 by
      rwa [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hK (norm_nonneg _))])
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hg
  intro n
  simp only [norm_mul,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ (n:ℝ)^k*(originCoefficientScale L ν)^n*‖ρ‖^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (origin_regular_coeff_bound L ν n) (by positivity)) (by positivity)
    _ = _ := by rw [mul_pow]; ring

theorem origin_regular_sum_summable (L : ℝ) (ν ρ : ℂ)
    (hρ : originCoefficientScale L ν*‖ρ‖ < 1) :
    Summable (fun n : ℕ => ‖originRegularCoeff L ν n*ρ^n‖) := by
  simpa only [pow_zero,one_mul] using origin_regular_weighted_summable L ν 0 ρ hρ

noncomputable def originConvergenceRadius (L : ℝ) (ν : ℂ) : ℝ≥0 :=
  ⟨(originCoefficientScale L ν)⁻¹,inv_nonneg.mpr (by linarith [origin_coefficient_scale_ge_one L ν])⟩

theorem origin_regular_series_radius (L : ℝ) (ν : ℂ) :
    (originConvergenceRadius L ν:ENNReal) ≤
      (FormalMultilinearSeries.ofScalars ℂ (originRegularCoeff L ν)).radius := by
  have hK : 0 < originCoefficientScale L ν := by linarith [origin_coefficient_scale_ge_one L ν]
  apply FormalMultilinearSeries.le_radius_of_bound _ 1
  intro n
  rw [FormalMultilinearSeries.ofScalars_norm]
  calc
    _ ≤ (originCoefficientScale L ν)^n*((originCoefficientScale L ν)⁻¹)^n :=
      mul_le_mul_of_nonneg_right (origin_regular_coeff_bound L ν n) (by positivity)
    _ = 1 := by rw [←mul_pow,mul_inv_cancel₀ hK.ne',one_pow]

theorem origin_regular_sum_analytic (L : ℝ) (ν ρ : ℂ)
    (hρ : originCoefficientScale L ν*‖ρ‖ < 1) : AnalyticAt ℂ (originRegularSum L ν) ρ := by
  let p := FormalMultilinearSeries.ofScalars ℂ (originRegularCoeff L ν)
  have hK : 0 < originCoefficientScale L ν := by linarith [origin_coefficient_scale_ge_one L ν]
  let r : ℝ≥0 := originConvergenceRadius L ν
  have hr0 : 0 < (r:ℝ) := inv_pos.2 hK
  have hr : (r:ENNReal) ≤ p.radius := origin_regular_series_radius L ν
  have hp : 0 < p.radius := lt_of_lt_of_le (by exact_mod_cast hr0) hr
  have hsmall : ‖ρ‖ < (r:ℝ) := by
    apply (mul_lt_mul_left hK).mp
    change originCoefficientScale L ν*‖ρ‖ < originCoefficientScale L ν*(originCoefficientScale L ν)⁻¹
    rwa [mul_inv_cancel₀ hK.ne']
  have hmem : ρ ∈ EMetric.ball 0 p.radius := by
    rw [EMetric.mem_ball,edist_zero_eq_enorm]
    apply lt_of_lt_of_le _ hr
    exact_mod_cast hsmall
  have ha := (p.hasFPowerSeriesOnBall hp).analyticAt_of_mem hmem
  change AnalyticAt ℂ (FormalMultilinearSeries.ofScalarsSum (originRegularCoeff L ν)) ρ at ha
  simpa only [FormalMultilinearSeries.ofScalarsSum_eq_tsum,smul_eq_mul,originRegularSum] using ha

theorem origin_regular_sum_zero (L : ℝ) (ν : ℂ) : originRegularSum L ν 0 = 1 := by
  unfold originRegularSum
  rw [tsum_eq_single 0]
  · simp [origin_regular_coeff_zero]
  · intro n hn
    simp [zero_pow hn]

end RWZ
