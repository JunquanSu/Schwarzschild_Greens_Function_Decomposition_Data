import RWZ.SpecialFrequencyStrengthContourDownCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace RWZ
open Set Filter Metric MeasureTheory
open scoped Topology Interval
set_option maxHeartbeats 1800000

noncomputable def strengthContourDownIntegral (σ:ℝ) (s:ℂ) : ℂ :=
  ∫t in Icc (0:ℝ) bankDerivativeHeight,
    (strengthContourDown σ t (-4)).1*(strengthContourDown σ t s).1

/-- Continuity of the actual finite-segment variation integral follows
from a proved whole-disk propagator bound and dominated convergence. -/
theorem strength_contour_down_integral_continuous {σ:ℝ} (hσ:σ=1 ∨ σ=-1) :
    ContinuousAt (strengthContourDownIntegral σ) (-4) := by
  obtain ⟨M,hM,hb⟩ := strength_contour_down_disk_bound hσ
  let T : Set ℝ := Icc 0 bankDerivativeHeight
  have hD : closedBall (-4:ℂ) (1/8:ℝ)∈𝓝 (-4:ℂ) :=
    mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0:ℝ)<1/8))) ball_subset_closedBall
  have hcont (s:ℂ) (hs:s≠0) : Continuous (fun t => (strengthContourDown σ t (-4)).1*(strengthContourDown σ t s).1) :=
    ((continuous_fst.comp (strength_contour_down_continuous hσ (by norm_num : (-4:ℂ)≠0))).mul
      (continuous_fst.comp (strength_contour_down_continuous hσ hs)))
  have hm : ∀ᶠ s:ℂ in 𝓝 (-4:ℂ), AEStronglyMeasurable
      (fun t => (strengthContourDown σ t (-4)).1*(strengthContourDown σ t s).1) (volume.restrict T) := by
    filter_upwards [hD] with s hs
    exact (hcont s (strength_contour_disk_frequency hs).2.2).aestronglyMeasurable.restrict
  have hbound : ∀ᶠ s:ℂ in 𝓝 (-4:ℂ), ∀ᵐ t ∂(volume.restrict T),
      ‖(strengthContourDown σ t (-4)).1*(strengthContourDown σ t s).1‖≤M^2 := by
    filter_upwards [hD] with s hs
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_mul,pow_two]
    exact mul_le_mul (hb (-4) (by simp) t ht).1 (hb s hs t ht).1 (norm_nonneg _) hM.le
  have hi : IntegrableOn (fun _:ℝ => M^2) T := integrableOn_const.mpr (Or.inr measure_Icc_lt_top)
  have hlim : ∀ᵐ t ∂(volume.restrict T), Tendsto
      (fun s:ℂ => (strengthContourDown σ t (-4)).1*(strengthContourDown σ t s).1) (𝓝 (-4:ℂ))
      (𝓝 ((strengthContourDown σ t (-4)).1*(strengthContourDown σ t (-4)).1)) := by
    filter_upwards [] with t
    exact tendsto_const_nhds.mul (strength_contour_down_analytic hσ t).continuousAt.fst
  exact tendsto_integral_filter_of_dominated_convergence (fun _:ℝ => M^2) hm hbound hi hlim

/-- Ordinary finite two-frequency Green identity on the actual vertical
descent. Its endpoints are the actual far state and physical real anchor. -/
theorem strength_contour_actual_down_variation {σ:ℝ} (hσ:σ=1 ∨ σ=-1) {s:ℂ} (hs:s≠0) :
    -ExteriorJost.speed σ*(s^2-16)*strengthContourDownIntegral σ s =
      strengthContourDownPairW σ s bankDerivativeHeight-strengthContourDownPairW σ s 0 := by
  have hc : Continuous (fun t => (strengthContourDown σ t (-4)).1*(strengthContourDown σ t s).1) :=
    (continuous_fst.comp (strength_contour_down_continuous hσ (by norm_num : (-4:ℂ)≠0))).mul
      (continuous_fst.comp (strength_contour_down_continuous hσ hs))
  have hcc : Continuous (fun t => -ExteriorJost.speed σ*(s^2-16)*
      ((strengthContourDown σ t (-4)).1*(strengthContourDown σ t s).1)) := continuous_const.mul hc
  have hi := hcc.intervalIntegrable (μ:=volume) 0 bankDerivativeHeight
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => strength_contour_down_pair_derivative hσ hs t) hi
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le bank_derivative_height_positive.le,
    ←integral_Icc_eq_integral_Ioc] at hh
  exact hh

end RWZ
