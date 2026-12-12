import RWZ.OriginSingularCoefficientSeries

namespace RWZ

theorem origin_singular_coefficient_one (L : ℝ) (ν : ℂ) :
    originSingularCoefficient L ν 1 = 2*originRegularCoeff L ν 1-1 := by
  have hh := origin_singular_coefficient_constraint L ν 1
  norm_num [originConvolution,originLinearCoefficient,Finset.sum_range_succ,
    origin_regular_coeff_zero,origin_singular_coefficient_zero] at hh
  linear_combination -hh

theorem origin_singular_coefficient_two (L : ℝ) (ν : ℂ) :
    originSingularCoefficient L ν 2 = -1+2*originRegularCoeff L ν 1-
      3*(originRegularCoeff L ν 1)^2+2*originRegularCoeff L ν 2 := by
  have hh := origin_singular_coefficient_constraint L ν 2
  norm_num [originConvolution,originLinearCoefficient,Finset.sum_range_succ,
    origin_regular_coeff_zero,origin_singular_coefficient_zero,origin_singular_coefficient_one] at hh
  linear_combination -hh

theorem origin_singular_coefficient_three (L : ℝ) (ν : ℂ) :
    originSingularCoefficient L ν 3 = -1+2*originRegularCoeff L ν 1-
      3*(originRegularCoeff L ν 1)^2+4*(originRegularCoeff L ν 1)^3+
      2*originRegularCoeff L ν 2-6*originRegularCoeff L ν 1*originRegularCoeff L ν 2+
      2*originRegularCoeff L ν 3 := by
  have hh := origin_singular_coefficient_constraint L ν 3
  norm_num [originConvolution,originLinearCoefficient,Finset.sum_range_succ,
    origin_regular_coeff_zero,origin_singular_coefficient_zero,origin_singular_coefficient_one,
    origin_singular_coefficient_two] at hh
  linear_combination -hh

theorem origin_singular_coefficient_four_jet (L : ℝ) (ν : ℂ) :
    originSingularCoefficient L ν 4 = -1+2*originRegularCoeff L ν 1-
      3*(originRegularCoeff L ν 1)^2+4*(originRegularCoeff L ν 1)^3-
      5*(originRegularCoeff L ν 1)^4+2*originRegularCoeff L ν 2-
      6*originRegularCoeff L ν 1*originRegularCoeff L ν 2+
      12*(originRegularCoeff L ν 1)^2*originRegularCoeff L ν 2-
      3*(originRegularCoeff L ν 2)^2+2*originRegularCoeff L ν 3-
      6*originRegularCoeff L ν 1*originRegularCoeff L ν 3+2*originRegularCoeff L ν 4 := by
  have hh := origin_singular_coefficient_constraint L ν 4
  norm_num [originConvolution,originLinearCoefficient,Finset.sum_range_succ,
    origin_regular_coeff_zero,origin_singular_coefficient_zero,origin_singular_coefficient_one,
    origin_singular_coefficient_two,origin_singular_coefficient_three] at hh
  linear_combination -hh

/-- The actual analytic fourth coefficient, not a formal candidate or an
assumed matching constant. -/
theorem origin_singular_coefficient_four (L : ℝ) (ν : ℂ) :
    originSingularCoefficient L ν 4 = (ν^2-((L:ℂ)*((L:ℂ)-2)/6)^2)/16 := by
  rw [origin_singular_coefficient_four_jet,origin_regular_coeff_one,origin_regular_coeff_two,
    origin_regular_coeff_three,origin_regular_coeff_four]
  ring

theorem origin_singular_physical_log_coefficient (L : ℝ) (ν : ℂ) :
    4*originSingularCoefficient L ν 4 = (ν^2-((L:ℂ)*((L:ℂ)-2)/6)^2)/4 := by
  rw [origin_singular_coefficient_four]
  ring

theorem origin_singular_log_exceptional_zeros (L : ℝ) :
    originSingularCoefficient L ((L:ℂ)*((L:ℂ)-2)/6) 4 = 0 ∧
      originSingularCoefficient L (-((L:ℂ)*((L:ℂ)-2)/6)) 4 = 0 := by
  constructor
  · rw [origin_singular_coefficient_four]; ring
  · rw [origin_singular_coefficient_four]; ring

end RWZ
