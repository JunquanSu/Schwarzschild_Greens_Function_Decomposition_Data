import RWZ.GeneralASStokesContourClosing
import RWZ.GeneralASStokesContourPrimitive

namespace RWZ
open Set Filter Metric Complex MeasureTheory
open scoped Topology Interval
set_option maxHeartbeats 2200000

theorem gasc_circle_density_continuous (ell:ℕ) (hell:2≤ell) {t:ℝ} (ht:0≤t) :
    Continuous (gascCircleDensity ell t) := by
  have hR := strength_contour_radius_large ht
  apply continuous_iff_continuousAt.mpr
  intro u
  have hz := strength_contour_sphere_regular hR
    (circleMap_mem_sphere _ (by linarith : 0≤strengthContourRadius t) u)
  have hD := (gasc_density_analytic ell hz.1 hz.2).continuousAt.comp
    (continuous_circleMap 0 (strengthContourRadius t)).continuousAt
  have hder : Continuous (fun θ => deriv (circleMap 0 (strengthContourRadius t)) θ) := by
    simp only [deriv_circleMap]
    fun_prop
  exact hder.continuousAt.mul hD

theorem gasc_circle_primitive_derivative (ell:ℕ) (hell:2≤ell) {t u:ℝ} (ht:0≤t)
    (hu:circleMap 0 (strengthContourRadius t) u∈strengthContourSlit) :
    HasDerivAt (fun v => gascRadialPrimitive ell (circleMap 0 (strengthContourRadius t) v))
      (gascCircleDensity ell t u) u := by
  have hh := (gasc_radial_primitive_derivative ell hu).scomp u
    (hasDerivAt_circleMap 0 (strengthContourRadius t) u)
  convert hh using 1
  simp only [gascCircleDensity,deriv_circleMap,smul_eq_mul]

/-- Literal actual endpoint/circle identity. Both radial image paths
are compared using a CONSTRUCTED primitive on their physical slit; no
homotopy or winding conclusion is provided by the caller. -/
theorem gasc_actual_circle_match (ell:ℕ) (hell:2≤ell) {t:ℝ} (ht:0≤t) :
    (∮ z in C((0:ℂ),strengthContourRadius t), gascDensity ell z) =
      gascRadialPrimitive ell (strengthContourRho 1 t)-
      gascRadialPrimitive ell (strengthContourRho (-1) t)+gascClosing ell t := by
  let a := strengthContourAngle t
  let b := 2*Real.pi-a
  have hθ := strength_contour_angle_range ht
  have hR := strength_contour_radius_large ht
  have hc := gasc_circle_density_continuous ell hell ht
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
    (fun u hu' => gasc_circle_primitive_derivative ell hell ht
      (hu u (by rw [uIcc_of_le hθ.1.le] at hu'; exact hu'))) (hc.intervalIntegrable (μ:=volume) 0 a)
  have hlower := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu' => gasc_circle_primitive_derivative ell hell ht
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
  change (∫ u in (0:ℝ)..(2*Real.pi),gascCircleDensity ell t u)=
    gascRadialPrimitive ell (strengthContourRho 1 t)-gascRadialPrimitive ell (strengthContourRho (-1) t)+
      (∫u in a..b,gascCircleDensity ell t u)
  linear_combination -hs2-hs1+hupper+hlower

theorem gasc_circle_period (ell:ℕ) {R:ℝ} (hR:2≤R) :
    (∮ z in C((0:ℂ),R),gascDensity ell z)=(∮ z in C((0:ℂ),2),gascDensity ell z) := by
  have ha (z:ℂ) (hz:2≤‖z‖) : AnalyticAt ℂ (gascDensity ell) z := by
    apply gasc_density_analytic ell
    · exact norm_pos_iff.mp (by linarith)
    · intro he
      have he' : z=1 := by linear_combination he
      rw [he',norm_one] at hz
      linarith
  apply Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    (by norm_num : (0:ℝ)<2) hR (s:=∅) countable_empty
  · intro z hz
    exact (ha z (by simpa only [mem_ball,dist_zero_right,not_lt] using hz.2)).continuousAt.continuousWithinAt
  · intro z hz
    exact (ha z (le_of_lt (by simpa only [mem_closedBall,dist_zero_right,not_le] using hz.1.2))).differentiableAt

/-- Actual radial-path difference, with all far-arc estimates proved,
converges to a literal circle integral enclosing both physical singularities.
This theorem contains no residue/Stokes evaluation premise. -/
theorem gasc_actual_radial_difference_limit (ell:ℕ) (hell:2≤ell) :
    Tendsto (fun t:ℝ => gascRadialPrimitive ell (strengthContourRho 1 t)-
      gascRadialPrimitive ell (strengthContourRho (-1) t)) atTop
      (𝓝 (∮ z in C((0:ℂ),2),gascDensity ell z)) := by
  have hh := (tendsto_const_nhds (x:=(∮ z in C((0:ℂ),2),gascDensity ell z))).sub
    (gasc_closing_atTop ell hell)
  simp only [sub_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have hc := gasc_actual_circle_match ell hell ht
  rw [gasc_circle_period ell (strength_contour_radius_large ht).le] at hc
  linear_combination hc

end RWZ
