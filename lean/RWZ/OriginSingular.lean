import RWZ.OriginFrobeniusState
import Mathlib.Analysis.Analytic.IsolatedZeros

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

/-- Actual analytic factor of the reduction-of-order differential. -/
noncomputable def originSingularFactor (L : ℝ) (ν ρ : ℂ) : ℂ :=
  1/((ρ-1)*(originRegularSum L ν ρ)^2)

theorem origin_singular_factor_zero (L : ℝ) (ν : ℂ) : originSingularFactor L ν 0 = -1 := by
  simp [originSingularFactor,origin_regular_sum_zero]

theorem origin_singular_factor_analytic (L : ℝ) (ν : ℂ) :
    AnalyticAt ℂ (originSingularFactor L ν) 0 := by
  have hg := origin_regular_sum_analytic L ν 0 (by simp)
  exact analyticAt_const.div ((analyticAt_id.sub analyticAt_const).mul (hg.pow 2))
    (by simp [origin_regular_sum_zero])

noncomputable def originSingularSlope (L : ℝ) (ν : ℂ) : ℕ → (ℂ → ℂ)
  | 0 => originSingularFactor L ν
  | n+1 => dslope (originSingularSlope L ν n) 0

noncomputable def originSingularCoefficient (L : ℝ) (ν : ℂ) (n : ℕ) : ℂ :=
  originSingularSlope L ν n 0

private theorem analytic_origin_dslope {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (dslope f 0) 0 := by
  obtain ⟨r,hr,ha⟩ := hf.exists_ball_analyticOnNhd
  have hd := (Complex.differentiableOn_dslope (ball_mem_nhds (0:ℂ) hr)).2 ha.differentiableOn
  exact hd.analyticOnNhd isOpen_ball 0 (by simpa only [mem_ball,dist_self] using hr)

theorem origin_singular_slope_analytic (L : ℝ) (ν : ℂ) (n : ℕ) :
    AnalyticAt ℂ (originSingularSlope L ν n) 0 := by
  induction n with
  | zero => exact origin_singular_factor_analytic L ν
  | succ n ih => exact analytic_origin_dslope ih

theorem origin_singular_coefficient_zero (L : ℝ) (ν : ℂ) :
    originSingularCoefficient L ν 0 = -1 := origin_singular_factor_zero L ν

theorem origin_singular_slope_identity (L : ℝ) (ν : ℂ) (n : ℕ) (ρ : ℂ) :
    originSingularSlope L ν n ρ = originSingularCoefficient L ν n+
      ρ*originSingularSlope L ν (n+1) ρ := by
  have hh := sub_smul_dslope (originSingularSlope L ν n) 0 ρ
  simp only [sub_zero,smul_eq_mul] at hh
  change _ = _+ρ*dslope (originSingularSlope L ν n) 0 ρ
  dsimp only [originSingularCoefficient]
  linear_combination -hh

/-- Exact identity of the ACTUAL analytic reduction factor, with an actual
analytic remainder. The fourth coefficient is not assumed to equal a
desired source constant. -/
theorem origin_singular_factor_taylor_identity (L : ℝ) (ν ρ : ℂ) :
    originSingularFactor L ν ρ = -1+originSingularCoefficient L ν 1*ρ+
      originSingularCoefficient L ν 2*ρ^2+originSingularCoefficient L ν 3*ρ^3+
      originSingularCoefficient L ν 4*ρ^4+ρ^5*originSingularSlope L ν 5 ρ := by
  have h0 := origin_singular_slope_identity L ν 0 ρ
  have h1 := origin_singular_slope_identity L ν 1 ρ
  have h2 := origin_singular_slope_identity L ν 2 ρ
  have h3 := origin_singular_slope_identity L ν 3 ρ
  have h4 := origin_singular_slope_identity L ν 4 ρ
  rw [origin_singular_coefficient_zero] at h0
  change originSingularFactor L ν ρ = _ at h0
  linear_combination h0+ρ*h1+ρ^2*h2+ρ^3*h3+ρ^4*h4

end RWZ
