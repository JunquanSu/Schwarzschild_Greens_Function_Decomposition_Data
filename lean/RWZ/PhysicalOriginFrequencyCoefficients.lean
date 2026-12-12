import RWZ.PhysicalOriginFrequencyNonzero

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def physicalOriginDenominatorCoeff (L : ℝ) (ν : ℂ) (n : ℕ) : ℂ :=
  originConvolution originLinearCoefficient
    (originConvolution (originRegularCoeff L ν) (originRegularCoeff L ν)) n

theorem physical_origin_frequency_denominator_zero (L : ℝ) (ν : ℂ) :
    physicalOriginDenominatorCoeff L ν 0 = -1 := by
  simp [physicalOriginDenominatorCoeff,originConvolution,originLinearCoefficient,
    origin_regular_coeff_zero]

theorem physical_origin_frequency_singular_recurrence (L : ℝ) (ν : ℂ) (n : ℕ) :
    originSingularCoefficient L ν (n+1) =
      ∑ k ∈ Finset.range (n+1), originSingularCoefficient L ν k*physicalOriginDenominatorCoeff L ν (n+1-k) := by
  have hh := origin_singular_coefficient_constraint L ν (n+1)
  rw [if_neg (show n+1 ≠ 0 by omega)] at hh
  change (∑ k ∈ Finset.range (n+1+1), originSingularCoefficient L ν k*
    physicalOriginDenominatorCoeff L ν (n+1-k))=0 at hh
  rw [Finset.sum_range_succ] at hh
  simp only [Nat.sub_self,physical_origin_frequency_denominator_zero,mul_neg,mul_one] at hh
  linear_combination -hh

theorem physical_origin_frequency_denominator_entire (L : ℝ) (n : ℕ) (ν : ℂ) :
    AnalyticAt ℂ (fun ζ => physicalOriginDenominatorCoeff L ζ n) ν := by
  unfold physicalOriginDenominatorCoeff originConvolution
  apply Finset.analyticAt_sum
  intro k _
  apply analyticAt_const.mul
  apply Finset.analyticAt_sum
  intro j _
  exact (physical_origin_frequency_coefficient_entire L j ν).mul
    (physical_origin_frequency_coefficient_entire L (n-k-j) ν)

/-- Every ACTUAL reduction-factor Taylor coefficient is entire in the
frequency, from the actual analytic product identity and its nonzero
constant coefficient, without a frequency-analyticity premise. -/
theorem physical_origin_frequency_singular_coefficient_entire (L : ℝ) (n : ℕ) (ν : ℂ) :
    AnalyticAt ℂ (fun ζ => originSingularCoefficient L ζ n) ν := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp only [origin_singular_coefficient_zero]; exact analyticAt_const
    | succ m =>
      simp_rw [physical_origin_frequency_singular_recurrence]
      apply Finset.analyticAt_sum
      intro k hk
      exact (ih k (Finset.mem_range.mp hk)).mul
        (physical_origin_frequency_denominator_entire L (m+1-k) ν)

theorem physical_origin_frequency_primitive_coefficient (L : ℝ) (ν : ℂ) (n : ℕ) :
    originSingularPrimitiveCoeff L ν n = originSingularCoefficient L ν (n+5) := by
  have hp := origin_singular_actual_series L ν
  have hB := hp.has_fpower_series_iterate_dslope_fslope 5
  have he : originSingularSlope L ν 5 = ((Function.swap dslope (0:ℂ))^[5]) (originSingularFactor L ν) := rfl
  rw [←he] at hB
  have hc := (origin_singular_slope_analytic L ν 5).hasFPowerSeriesAt
  have hq := hc.eq_formalMultilinearSeries hB
  have hh := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ => q.coeff n) hq
  simpa only [FormalMultilinearSeries.coeff_ofScalars,
    FormalMultilinearSeries.coeff_iterate_fslope,originSingularPrimitiveCoeff] using hh

theorem physical_origin_frequency_primitive_coefficient_entire (L : ℝ) (n : ℕ) (ν : ℂ) :
    AnalyticAt ℂ (fun ζ => originSingularPrimitiveCoeff L ζ n) ν := by
  simp_rw [physical_origin_frequency_primitive_coefficient]
  exact physical_origin_frequency_singular_coefficient_entire L (n+5) ν

theorem physical_origin_frequency_factor_spatial (L : ℝ) (ν0 ζ ρ : ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hζ : ζ ∈ closedBall ν0 (A+1))
    (hρ : physicalOriginFrequencyScale L ν0 A*‖ρ‖ < 1/4) :
    AnalyticAt ℂ (originSingularFactor L ζ) ρ := by
  have hK := physical_origin_frequency_scale_bound L ν0 ζ A hA hζ
  have hg := origin_regular_sum_analytic L ζ ρ
    ((mul_le_mul_of_nonneg_right hK (norm_nonneg ρ)).trans_lt (by linarith))
  have hn := physical_origin_frequency_regular_nonzero L ν0 ζ ρ A hA hζ hρ
  have hM := physical_origin_frequency_scale_ge_one L ν0 A
  have hr : ‖ρ‖ < 1/4 := by nlinarith [norm_nonneg ρ]
  have h1 : ρ-1 ≠ 0 := by intro hh; rw [sub_eq_zero.mp hh,norm_one] at hr; norm_num at hr
  exact analyticAt_const.div ((analyticAt_id.sub analyticAt_const).mul (hg.pow 2))
    (mul_ne_zero h1 (pow_ne_zero 2 hn.2))

end RWZ
