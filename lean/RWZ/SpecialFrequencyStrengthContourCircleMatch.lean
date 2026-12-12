import RWZ.SpecialFrequencyStrengthContourClosing

namespace RWZ
open Set Filter Metric Complex MeasureTheory
open scoped Topology Interval
set_option maxHeartbeats 2200000

theorem strength_contour_circle_density_continuous {t:ℝ} (ht:0≤t) :
    Continuous (strengthContourCircleDensity t) := by
  have hR := strength_contour_radius_large ht
  apply continuous_iff_continuousAt.mpr
  intro u
  have hz := strength_contour_sphere_regular hR
    (circleMap_mem_sphere _ (by linarith : 0≤strengthContourRadius t) u)
  have hD := (strength_contour_density_analytic hz.1 hz.2).continuousAt.comp
    (continuous_circleMap 0 (strengthContourRadius t)).continuousAt
  have hder : Continuous (fun θ => deriv (circleMap 0 (strengthContourRadius t)) θ) := by
    simp only [deriv_circleMap]
    fun_prop
  exact hder.continuousAt.mul hD

theorem strength_contour_circle_primitive_derivative {t u:ℝ} (ht:0≤t)
    (hu:circleMap 0 (strengthContourRadius t) u∈strengthContourSlit) :
    HasDerivAt (fun v => strengthContourRadialPrimitive (circleMap 0 (strengthContourRadius t) v))
      (strengthContourCircleDensity t u) u := by
  have hh := (strength_contour_radial_primitive_derivative hu).scomp u
    (hasDerivAt_circleMap 0 (strengthContourRadius t) u)
  convert hh using 1
  simp only [strengthContourCircleDensity,deriv_circleMap,smul_eq_mul]

/-- Literal actual endpoint/circle identity. Both radial image paths
are compared using a CONSTRUCTED primitive on their physical slit; no
homotopy or winding conclusion is provided by the caller. -/
theorem strength_contour_actual_circle_match {t:ℝ} (ht:0≤t) :
    (∮ z in C((0:ℂ),strengthContourRadius t), strengthDerivativeDensity z) =
      strengthContourRadialPrimitive (strengthContourRho 1 t)-
      strengthContourRadialPrimitive (strengthContourRho (-1) t)+strengthContourClosing t := by
  let a := strengthContourAngle t
  let b := 2*Real.pi-a
  have hθ := strength_contour_angle_range ht
  have hR := strength_contour_radius_large ht
  have hc := strength_contour_circle_density_continuous ht
  have hu (u:ℝ) (hu:u∈Icc 0 a) : circleMap 0 (strengthContourRadius t) u∈strengthContourSlit :=
    strength_contour_circle_slit hR ⟨by dsimp [a] at hu; linarith [Real.pi_pos,hu.1],by dsimp [a] at hu; linarith [hu.2]⟩
  have hl (u:ℝ) (hu:u∈Icc b (2*Real.pi)) : circleMap 0 (strengthContourRadius t) u∈strengthContourSlit := by
    have hp := periodic_circleMap (0:ℂ) (strengthContourRadius t) (u-2*Real.pi)
    simp only [sub_add_cancel] at hp
    rw [hp]
    apply strength_contour_circle_slit hR
    dsimp [a,b] at hu
    constructor <;> linarith [hu.1,hu.2,Real.pi_pos]
  have hupper := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu' => strength_contour_circle_primitive_derivative ht
      (hu u (by rw [uIcc_of_le hθ.1.le] at hu'; exact hu'))) (hc.intervalIntegrable (μ:=volume) 0 a)
  have hlower := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu' => strength_contour_circle_primitive_derivative ht
      (hl u (by rw [uIcc_of_le (show b≤2*Real.pi by dsimp [b]; linarith [hθ.1])] at hu'; exact hu')))
    (hc.intervalIntegrable (μ:=volume) b (2*Real.pi))
  have hs1 := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ:=volume) 0 a) (hc.intervalIntegrable (μ:=volume) a b)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ:=volume) 0 b) (hc.intervalIntegrable (μ:=volume) b (2*Real.pi))
  have hp := periodic_circleMap (0:ℂ) (strengthContourRadius t) 0
  simp only [zero_add] at hp
  have huEnd : circleMap 0 (strengthContourRadius t) a=strengthContourRho 1 t := strength_contour_circle_upper t
  have hlEnd : circleMap 0 (strengthContourRadius t) b=strengthContourRho (-1) t := strength_contour_circle_lower ht
  rw [huEnd] at hupper
  rw [hlEnd,hp] at hlower
  change (∫ u in (0:ℝ)..(2*Real.pi),strengthContourCircleDensity t u)=
    strengthContourRadialPrimitive (strengthContourRho 1 t)-strengthContourRadialPrimitive (strengthContourRho (-1) t)+
      (∫u in a..b,strengthContourCircleDensity t u)
  linear_combination -hs2-hs1+hupper+hlower

/-- The actual outward upper-minus-lower primitive limit is the
positive circle integral. Reversing both paths gives the physical
clockwise incoming order. The closing contribution is proved to vanish. -/
theorem strength_contour_actual_radial_difference_limit :
    Tendsto (fun t:ℝ => strengthContourRadialPrimitive (strengthContourRho 1 t)-
      strengthContourRadialPrimitive (strengthContourRho (-1) t)) atTop
      (𝓝 (2*Real.pi*Complex.I*(strengthContourLog0+Complex.exp 8*strengthContourLog1))) := by
  have hh := (tendsto_const_nhds (x:=2*Real.pi*Complex.I*(strengthContourLog0+Complex.exp 8*strengthContourLog1))).sub
    strength_contour_closing_atTop
  simp only [sub_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have hc := strength_contour_actual_circle_match ht
  rw [strength_contour_actual_circle_integral (strength_contour_radius_large ht)] at hc
  linear_combination hc

end RWZ
