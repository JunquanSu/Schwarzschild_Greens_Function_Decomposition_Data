import RWZ.LowFrequencyBranchFirstSpatialFarSeries

namespace RWZ.LowFrequencyBranchFirst.SpatialFar
open Set Filter
open scoped Topology NNReal ENNReal

noncomputable def scalarDerivativeSeries (p : FormalMultilinearSeries ℂ ℂ ℂ) :
    FormalMultilinearSeries ℂ ℂ ℂ :=
  (ContinuousLinearMap.apply ℂ ℂ (1:ℂ)).compFormalMultilinearSeries p.derivSeries

theorem scalar_derivative_coeff (p : FormalMultilinearSeries ℂ ℂ ℂ) (n : ℕ) :
    (scalarDerivativeSeries p).coeff n=((n+1:ℕ):ℂ)*p.coeff (n+1) := by
  change p.derivSeries.coeff n 1=((n+1:ℕ):ℂ)*p.coeff (n+1)
  rw [FormalMultilinearSeries.derivSeries_coeff_one,nsmul_eq_mul]

theorem scalar_derivative_expansion {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f p 0 r) :
    HasFPowerSeriesOnBall (deriv f) (scalarDerivativeSeries p) 0 r := by
  exact (ContinuousLinearMap.apply ℂ ℂ (1:ℂ)).comp_hasFPowerSeriesOnBall hf.fderiv

theorem scalar_coeff_hasSum {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f p 0 r) {z : ℂ} (hz : z ∈ EMetric.ball (0:ℂ) r) :
    HasSum (fun n => p.coeff n*z^n) (f z) := by
  have hh := hf.hasSum hz
  simp only [zero_add] at hh
  convert hh using 1
  funext n
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul]
  ring

theorem series_coeff (ell n : ℕ) : (series ell).coeff n=(coefficient ell n:ℂ) := by
  simp [series,FormalMultilinearSeries.coeff,ContinuousMultilinearMap.mkPiRing_apply]

/-- First and second derivatives come from differentiating the genuine
analytic series on its disk, not from differentiating a pointwise O term. -/
theorem actual_profile_derivative_hasSum (ell : ℕ) (hell : 2 ≤ ell) {z : ℂ}
    (hz : z ∈ EMetric.ball (0:ℂ) (seriesRadius ell:ℝ≥0∞)) :
    HasSum (fun n => ((n+1:ℕ):ℂ)*(coefficient ell (n+1):ℂ)*z^n) (deriv (profile ell) z) := by
  have hh := scalar_coeff_hasSum (scalar_derivative_expansion (actual_profile_power_expansion ell hell)) hz
  simpa only [scalar_derivative_coeff,series_coeff] using hh

theorem actual_profile_second_hasSum (ell : ℕ) (hell : 2 ≤ ell) {z : ℂ}
    (hz : z ∈ EMetric.ball (0:ℂ) (seriesRadius ell:ℝ≥0∞)) :
    HasSum (fun n => ((n+1:ℕ):ℂ)*((n+2:ℕ):ℂ)*(coefficient ell (n+2):ℂ)*z^n)
      (deriv (deriv (profile ell)) z) := by
  have hh := scalar_coeff_hasSum (scalar_derivative_expansion
    (scalar_derivative_expansion (actual_profile_power_expansion ell hell))) hz
  simpa only [scalar_derivative_coeff,series_coeff,Nat.add_assoc,show (1:ℕ)+1=2 by rfl,mul_assoc] using hh

end RWZ.LowFrequencyBranchFirst.SpatialFar
