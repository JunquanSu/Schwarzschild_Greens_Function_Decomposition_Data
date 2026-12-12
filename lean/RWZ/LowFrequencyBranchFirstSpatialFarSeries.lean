import RWZ.LowFrequencyBranchFirstSpatialFarCoefficients
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.FDeriv.Analytic

namespace RWZ.LowFrequencyBranchFirst.SpatialFar
open Set Filter
open scoped Topology NNReal ENNReal

noncomputable def series (ell : ℕ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (coefficient ell n:ℂ)

noncomputable def profile (ell : ℕ) : ℂ → ℂ := (series ell).sum

noncomputable def seriesRadius (ell : ℕ) : ℝ≥0 := ⟨1/growth ell,by unfold growth;positivity⟩

theorem growth_pos (ell : ℕ) : 0 < growth ell := by unfold growth;positivity

theorem series_norm (ell : ℕ) (hell : 2 ≤ ell) (n : ℕ) :
    ‖series ell n‖=coefficient ell n := by
  simp only [series,ContinuousMultilinearMap.norm_mkPiRing,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (coefficient_bound ell hell n).1]

theorem actual_series_radius (ell : ℕ) (hell : 2 ≤ ell) :
    (seriesRadius ell:ℝ≥0∞) ≤ (series ell).radius := by
  have hB := growth_pos ell
  apply (series ell).le_radius_of_bound (1:ℝ)
  intro n
  rw [series_norm ell hell n]
  change coefficient ell n*(1/growth ell)^n ≤ 1
  calc
    _ ≤ (growth ell)^n*(1/growth ell)^n := mul_le_mul_of_nonneg_right (coefficient_bound ell hell n).2 (by positivity)
    _ = 1 := by rw [←mul_pow,mul_one_div_cancel (growth_pos ell).ne',one_pow]

/-- A genuine convergent analytic series, before its physical static
solution identification. Its radius is derived from the actual
coefficient recurrence, not a caller analyticity premise. -/
theorem actual_profile_power_expansion (ell : ℕ) (hell : 2 ≤ ell) :
    HasFPowerSeriesOnBall (profile ell) (series ell) 0 (seriesRadius ell) := by
  have hB := growth_pos ell
  have hr : 0 < (seriesRadius ell:ℝ≥0∞) := ENNReal.coe_pos.mpr (by
    change 0 < 1/growth ell;positivity)
  refine ⟨actual_series_radius ell hell,hr,?_⟩
  intro z hz
  simpa only [zero_add] using (series ell).hasSum (EMetric.ball_subset_ball (actual_series_radius ell hell) hz)

theorem actual_profile_analytic (ell : ℕ) (hell : 2 ≤ ell) :
    AnalyticOnNhd ℂ (profile ell) (Metric.ball 0 (seriesRadius ell)) := by
  intro z hz
  exact (actual_profile_power_expansion ell hell).analyticAt_of_mem (by
    simpa only [Metric.emetric_ball_nnreal] using hz)

theorem actual_profile_zero (ell : ℕ) (hell : 2 ≤ ell) : profile ell 0=1 := by
  have hf := (actual_profile_power_expansion ell hell).coeff_zero (fun _ => (0:ℂ))
  simpa [series,ContinuousMultilinearMap.mkPiRing_apply,coefficient] using hf.symm

/-- Uniform exterior-series error; it will be consumed only after
matching the constructed series to the SAME actual static field. -/
theorem actual_profile_linear_bound (ell : ℕ) (hell : 2 ≤ ell) {z : ℂ}
    (hz : ‖z‖ ≤ 1/(2*growth ell)) : ‖profile ell z-1‖ ≤ 2*growth ell*‖z‖ := by
  let q := growth ell*‖z‖
  have hB := growth_pos ell
  have hq0 : 0 ≤ q := by dsimp [q];positivity
  have hq : q ≤ 1/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    have hh := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hB)).mp hz
    dsimp [q]
    nlinarith
  have hterms (n : ℕ) : ‖series ell n (fun _ => z)‖ ≤ 1*q^n := by
    calc
      _ ≤ ‖series ell n‖*∏ _i : Fin n,‖z‖ := ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ (growth ell)^n*‖z‖^n := by
        simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
        rw [series_norm ell hell n]
        exact mul_le_mul_of_nonneg_right (coefficient_bound ell hell n).2 (by positivity)
      _ = _ := by dsimp [q];rw [mul_pow,one_mul]
  have hzB : z ∈ EMetric.ball (0:ℂ) (seriesRadius ell:ℝ≥0∞) := by
    rw [Metric.emetric_ball_nnreal,Metric.mem_ball,dist_zero_right]
    change ‖z‖ < 1/growth ell
    have hh : 1/(2*growth ell) < 1/growth ell := by
      apply one_div_lt_one_div_of_lt hB
      linarith
    exact hz.trans_lt hh
  have hsum := (actual_profile_power_expansion ell hell).hasSum hzB
  simp only [zero_add] at hsum
  have hg := norm_sub_le_of_geometric_bound_of_hasSum (by linarith : q<1) hterms hsum 1
  have hp : (∑ n ∈ Finset.range 1,series ell n (fun _ => z))=(1:ℂ) := by
    simp [series,ContinuousMultilinearMap.mkPiRing_apply,coefficient]
  rw [hp,norm_sub_rev] at hg
  apply hg.trans
  simp only [pow_one,one_mul]
  calc
    q/(1-q) ≤ 2*q := by
      apply (div_le_iff₀ (by linarith : 0 < 1-q)).mpr
      nlinarith
    _ = _ := by dsimp [q];ring

end RWZ.LowFrequencyBranchFirst.SpatialFar
