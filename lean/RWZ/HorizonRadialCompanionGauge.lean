import RWZ.HorizonRadialCompanionGeometry

namespace RWZ.HorizonRadialCompanion
open Set Filter Metric Complex
open scoped Topology

theorem argument_zero : argument 0=0 := HorizonObstructionLeaver.horizonCoordinate_zero

theorem argument_analytic (q : ℂ) : AnalyticAt ℂ argument q :=
  HorizonObstructionLeaver.horizonCoordinate_analytic q

noncomputable def gaugeValue (L : ℝ) (s q : ℂ) : ℂ :=
  Complex.exp (s*(1+q))*physicalFrobeniusEulerSum (physicalRWCoeff L) s 0 (argument q)

noncomputable def gaugeFirst (L : ℝ) (s q : ℂ) : ℂ :=
  Complex.exp (s*(1+q))*(s*physicalFrobeniusEulerSum (physicalRWCoeff L) s 0 (argument q)+
    physicalFrobeniusEulerSum (physicalRWCoeff L) s 1 (argument q))

theorem gauge_value_analytic (L : ℝ) (s : ℂ) :
    AnalyticOnNhd ℂ (gaugeValue L s) (ball 0 radius) := by
  intro q hq
  have ha : argument q∈ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (argument_bound (mem_ball_zero_iff.mp hq))
  unfold gaugeValue
  exact ((analyticAt_const.mul (analyticAt_const.add analyticAt_id)).cexp).mul
    ((physical_rw_frobenius_unit_disk L s 0 _ ha).comp (argument_analytic q))

theorem gauge_first_analytic (L : ℝ) (s : ℂ) :
    AnalyticOnNhd ℂ (gaugeFirst L s) (ball 0 radius) := by
  intro q hq
  have ha : argument q∈ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (argument_bound (mem_ball_zero_iff.mp hq))
  unfold gaugeFirst
  exact ((analyticAt_const.mul (analyticAt_const.add analyticAt_id)).cexp).mul
    ((analyticAt_const.mul ((physical_rw_frobenius_unit_disk L s 0 _ ha).comp (argument_analytic q))).add
      ((physical_rw_frobenius_unit_disk L s 1 _ ha).comp (argument_analytic q)))

/-- Exact actual radial gauge anchor; the factor exp(s) is not reset to 1. -/
theorem actual_gauge_value_zero (L : ℝ) (s : ℂ) : gaugeValue L s 0=Complex.exp s := by
  unfold gaugeValue
  rw [argument_zero,(physical_frobenius_unit_state (physicalRWCoeff L) s).1]
  simp

theorem actual_gauge_first_zero (L : ℝ) (s : ℂ) : gaugeFirst L s 0=s*Complex.exp s := by
  unfold gaugeFirst
  rw [argument_zero,(physical_frobenius_unit_state (physicalRWCoeff L) s).1,
    (physical_frobenius_unit_state (physicalRWCoeff L) s).2]
  simp [mul_comm]

theorem actual_gauge_unit_rows (L : ℝ) (s : ℂ) :
    Tendsto (gaugeValue L s) (𝓝 (0:ℂ)) (𝓝 (Complex.exp s)) ∧
    Tendsto (gaugeFirst L s) (𝓝 (0:ℂ)) (𝓝 (s*Complex.exp s)) := by
  have h0 : (0:ℂ)∈ball 0 radius := mem_ball_zero_iff.mpr (by simpa using radius_positive)
  exact ⟨by simpa only [actual_gauge_value_zero] using (gauge_value_analytic L s 0 h0).continuousAt.tendsto,
    by simpa only [actual_gauge_first_zero] using (gauge_first_analytic L s 0 h0).continuousAt.tendsto⟩

end RWZ.HorizonRadialCompanion
