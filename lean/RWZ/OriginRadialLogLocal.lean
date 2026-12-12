import RWZ.OriginRadialLogLaurent

namespace RWZ.OriginRadialLog
open Set Filter Metric Complex
open scoped Topology

theorem regular_value_hasDeriv (L : ℝ) (ν : ℂ) {r : ℂ}
    (hs : originCoefficientScale L ν*‖r‖<1) (h0 : r≠0) (h1 : r-1≠0) :
    HasDerivAt (originRegularPhysical L ν) ((r/(r-1))*originRegularXState L ν r) r := by
  have hd := (origin_regular_physical_analytic L ν r hs).differentiableAt.hasDerivAt
  apply hd.congr_deriv
  unfold originRegularXState
  field_simp (disch := simp [h0,h1]) [h0,h1]
  ring

theorem regular_first_analytic (L : ℝ) (ν : ℂ) {r : ℂ}
    (hs : originCoefficientScale L ν*‖r‖<1) (h0 : r≠0) :
    AnalyticAt ℂ (originRegularXState L ν) r := by
  exact ((analyticAt_id.sub analyticAt_const).div analyticAt_id h0).mul
    ((origin_regular_physical_analytic L ν r hs).deriv)

theorem regular_first_hasDeriv (L : ℝ) (ν : ℂ) {r : ℂ}
    (hs : originCoefficientScale L ν*‖r‖<1) (h0 : r≠0) (h1 : r-1≠0) :
    HasDerivAt (originRegularXState L ν)
      ((r/(r-1))*(ν^2+complexRWPotential L r)*originRegularPhysical L ν r) r := by
  have hd := (regular_first_analytic L ν hs h0).differentiableAt.hasDerivAt
  have he := origin_regular_physical_x_ode L ν r hs h0
  apply hd.congr_deriv
  apply mul_left_cancel₀ (div_ne_zero h1 h0)
  rw [he]
  field_simp (disch := simp [h0,h1]) [h0,h1]
  ring

theorem regular_value_nonzero (L : ℝ) (ν : ℂ) {r : ℂ} (h0 : r≠0)
    (ha : originRegularSum L ν r≠0) : originRegularPhysical L ν r≠0 :=
  mul_ne_zero (pow_ne_zero 3 h0) ha

/-- One radius supplies every actual local analytic/unit condition.
No unknown radius,unit estimate or primitive premise is supplied. -/
theorem actual_local_disk (L : ℝ) (ν : ℂ) :
    ∃δ : ℝ,0<δ ∧ ∀r : ℂ,‖r‖<δ→
      originCoefficientScale L ν*‖r‖<1 ∧ originRegularSum L ν r≠0 ∧ r-1≠0 ∧
      HasDerivAt (primitive L ν) (tail L ν 5 r) r ∧ AnalyticAt ℂ (primitive L ν) r := by
  obtain ⟨R,hR,hP⟩ := actual_primitive_exists_disk L ν
  have ha := (origin_regular_sum_analytic L ν 0 (by simp)).continuousAt
  have hn : ∀ᶠr : ℂ in 𝓝 0,originRegularSum L ν r≠0 := by
    exact ha.eventually_ne (by rw [origin_regular_sum_zero];norm_num)
  have hb : ∀ᶠr : ℂ in 𝓝 0,‖r‖<R := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) hR] with r hr
    exact mem_ball_zero_iff.mp hr
  have he := (origin_local_convergence L ν).and (hn.and hb)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨δ,hδ,fun r hr=>?_⟩
  have hh : originCoefficientScale L ν*‖r‖<1 ∧ originRegularSum L ν r≠0 ∧ ‖r‖<R :=
    hball (mem_ball_zero_iff.mpr hr)
  refine ⟨hh.1,hh.2.1,?_,(hP r hh.2.2).1,(hP r hh.2.2).2⟩
  intro h
  have hr1 : r=1 := sub_eq_zero.mp h
  have hh1 := hh.1
  rw [hr1,norm_one,mul_one] at hh1
  linarith [origin_coefficient_scale_ge_one L ν]

end RWZ.OriginRadialLog
