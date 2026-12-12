import RWZ.HorizonCauchy

namespace RWZ
open Real Set MeasureTheory
open scoped Topology NNReal

/-- Any proved series representation has the actual derivative/factorial coefficients. -/
theorem horizon_taylor_eq_seriesCoeff {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) (n : ℕ) :
    horizonTaylorCoefficient f n = p.coeff n := by
  have he := hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ => q.coeff n) he

/-- Exact regular counterterm series, constructed from the actual geometric sum. -/
theorem horizon_counterterm_has_series :
    HasFPowerSeriesAt (fun z : ℂ => z/(1-z)^2)
      (FormalMultilinearSeries.ofScalars ℂ (fun n => (n:ℂ))) 0 := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n => (n:ℂ))
  let R : ℝ≥0 := 1/2
  have hs : Summable (fun n : ℕ => ‖p n‖*(R:ℝ)^n) := by
    simpa [p, R, FormalMultilinearSeries.ofScalars_norm, Complex.norm_natCast] using
      (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1)).summable
  have hp : HasFPowerSeriesOnBall (fun z : ℂ => z/(1-z)^2) p 0 R := by
    refine ⟨p.le_radius_of_summable hs, by norm_num [R], ?_⟩
    intro z hz
    rw [Metric.emetric_ball_nnreal] at hz
    have hz1 : ‖z‖ < 1 := (mem_ball_zero_iff.mp hz).trans (by norm_num [R])
    simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using
      hasSum_coe_mul_geometric_of_norm_lt_one hz1
  exact hp.hasFPowerSeriesAt

/-- In particular the actual n-th coefficient of z/(1-z)^2 is n. -/
theorem horizon_counterterm_coefficient (n : ℕ) :
    horizonTaylorCoefficient (fun z : ℂ => z/(1-z)^2) n = (n:ℂ) := by
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using
    horizon_taylor_eq_seriesCoeff horizon_counterterm_has_series n

theorem horizon_series_coeff_smul (p : FormalMultilinearSeries ℂ ℂ ℂ) (α : ℂ) (n : ℕ) :
    (α • p).coeff n = α*p.coeff n := rfl

theorem horizon_series_coeff_sub (p q : FormalMultilinearSeries ℂ ℂ ℂ) (n : ℕ) :
    (p-q).coeff n = p.coeff n-q.coeff n := rfl

/-- The weighted physical subtraction uses the exact coefficient alpha*n. -/
theorem horizon_scaled_counterterm_coefficient (α : ℂ) (n : ℕ) :
    horizonTaylorCoefficient (fun z : ℂ => α*z/(1-z)^2) n = α*(n:ℂ) := by
  have hp := horizon_counterterm_has_series.const_smul (c := α)
  have hc := horizon_taylor_eq_seriesCoeff hp n
  rw [horizon_series_coeff_smul, FormalMultilinearSeries.coeff_ofScalars] at hc
  have he : (α • (fun z : ℂ => z/(1-z)^2 : ℂ → ℂ)) = (fun z : ℂ => α*z/(1-z)^2) := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  rw [he] at hc
  exact hc

/-- Analytic subtraction is coefficient subtraction for actual Taylor coefficients. -/
theorem horizon_taylor_sub {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    horizonTaylorCoefficient (fun z => f z-g z) n =
      horizonTaylorCoefficient f n-horizonTaylorCoefficient g n := by
  have hc := horizon_taylor_eq_seriesCoeff
    (hf.hasFPowerSeriesAt.sub hg.hasFPowerSeriesAt) n
  rw [horizon_series_coeff_sub, FormalMultilinearSeries.coeff_ofScalars,
    FormalMultilinearSeries.coeff_ofScalars] at hc
  exact hc

theorem horizon_counterterm_analytic (α : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => α*z/(1-z)^2) 0 := by
  apply AnalyticAt.div
  · exact analyticAt_const.mul analyticAt_id
  · exact (analyticAt_const.sub analyticAt_id).pow 2
  · norm_num

theorem horizon_remainder_coefficient {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (α : ℂ) (n : ℕ) :
    horizonTaylorCoefficient (fun z => f z-α*z/(1-z)^2) n =
      horizonTaylorCoefficient f n-α*(n:ℂ) := by
  rw [horizon_taylor_sub hf (horizon_counterterm_analytic α), horizon_scaled_counterterm_coefficient]

@[simp] theorem horizon_taylor_zero (f : ℂ → ℂ) : horizonTaylorCoefficient f 0 = f 0 := by
  simp [horizonTaylorCoefficient, iteratedDeriv_zero]

end RWZ
