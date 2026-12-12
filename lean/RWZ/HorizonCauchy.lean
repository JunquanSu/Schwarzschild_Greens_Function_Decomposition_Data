import RWZ.HorizonCauchyAngular

namespace RWZ
open Real Set MeasureTheory
open scoped Topology

/-- Actual Taylor normalization, not a freely chosen coefficient sequence. -/
noncomputable def horizonTaylorCoefficient (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f 0 / (n.factorial : ℂ)

/-- The contour coefficient is the actual derivative divided by n!. -/
theorem horizon_taylor_eq_cauchy {f : ℂ → ℂ} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1)) (hr : 0 < r) (hr1 : r < 1) (n : ℕ) :
    horizonTaylorCoefficient f n = cauchyPowerSeries f 0 r n (fun _ => 1) := by
  let R : NNReal := ⟨r,hr.le⟩
  have hd : DifferentiableOn ℂ f (Metric.closedBall 0 (R:ℝ)) :=
    hf.differentiableOn.mono (Metric.closedBall_subset_ball hr1)
  have hp := hd.hasFPowerSeriesOnBall (R := R) hr
  have ht := (hf 0 (Metric.mem_ball_self (by norm_num : (0:ℝ) < 1))).hasFPowerSeriesAt
  have he := ht.eq_formalMultilinearSeries hp.hasFPowerSeriesAt
  have hc := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p n (fun _ => 1)) he
  simpa only [FormalMultilinearSeries.apply_eq_prod_smul_coeff,
    FormalMultilinearSeries.coeff_ofScalars, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, one_pow, one_smul] using hc

/-- The explicit Cauchy contour formula for the actual Taylor coefficient. -/
theorem horizon_taylor_cauchy_formula {f : ℂ → ℂ} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1)) (hr : 0 < r) (hr1 : r < 1) (n : ℕ) :
    horizonTaylorCoefficient f n = (2*π*Complex.I:ℂ)⁻¹ *
      ∮ z in C(0,r), z⁻¹^n*z⁻¹*f z := by
  rw [horizon_taylor_eq_cauchy hf hr hr1 n, cauchyPowerSeries_apply]
  simp only [sub_zero, one_div, smul_eq_mul, mul_assoc]

/-- Primitive weighted control is integrated, rather than replaced by its supremum. -/
theorem horizon_weighted_angular_norm {f : ℂ → ℂ} {C r : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1)) (hC : 0 ≤ C)
    (hb : ∀ z : ℂ, ‖z‖ < 1 → ‖1-z‖*sqrt ‖1-z‖*‖f z‖ ≤ C)
    (hr : 0 ≤ r) (hr1 : r < 1) :
    (∫ t in (0:ℝ)..2*π, ‖f (circleMap 0 r t)‖) ≤ 32*C/sqrt (1-r) := by
  have hm (t : ℝ) : ‖circleMap 0 r t‖ = r := by
    simpa only [Metric.mem_sphere, dist_zero_right] using circleMap_mem_sphere (0:ℂ) hr t
  have hc : Continuous (fun t : ℝ => f (circleMap 0 r t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply (hf _ (by simpa only [Metric.mem_ball, dist_zero_right, hm] using hr1)).continuousAt.comp
    exact (continuous_circleMap (0:ℂ) r).continuousAt
  have hk := horizon_angular_kernel_continuous hr hr1
  have hi : (∫ t in (0:ℝ)..2*π, ‖f (circleMap 0 r t)‖) ≤
      ∫ t in (0:ℝ)..2*π, C*horizonAngularKernel r t := by
    apply intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (hc.norm.intervalIntegrable _ _) ((continuous_const.mul hk).intervalIntegrable _ _)
    intro t _
    have hd := horizon_circle_distance_pos hr hr1 t
    have hprod := mul_pos hd (sqrt_pos.mpr hd)
    have hw := hb (circleMap 0 r t) (by rw [hm]; exact hr1)
    dsimp [horizonAngularKernel]
    rw [mul_one_div]
    apply (le_div_iff₀ hprod).mpr
    simpa only [mul_comm] using hw
  calc
    _ ≤ _ := hi
    _ = C*(∫ t in (0:ℝ)..2*π, horizonAngularKernel r t) :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ C*(32/sqrt (1-r)) := mul_le_mul_of_nonneg_left
      (horizon_angular_integral_zero_two_pi hr hr1) hC
    _ = _ := by ring

/-- The averaged Cauchy norm estimate, with the actual Taylor normalization. -/
theorem horizon_taylor_average_bound {f : ℂ → ℂ} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1)) (hr : 0 < r) (hr1 : r < 1) (n : ℕ) :
    ‖horizonTaylorCoefficient f n‖ ≤
      ((2*π)⁻¹*(∫ t in (0:ℝ)..2*π, ‖f (circleMap 0 r t)‖))*(r⁻¹)^n := by
  calc
    _ = ‖cauchyPowerSeries f 0 r n (fun _ => 1)‖ :=
      congrArg norm (horizon_taylor_eq_cauchy hf hr hr1 n)
    _ ≤ ‖cauchyPowerSeries f 0 r n‖ := by
      simpa using (cauchyPowerSeries f 0 r n).le_opNorm (fun _ => 1)
    _ ≤ _ := by simpa only [abs_of_nonneg hr.le] using norm_cauchyPowerSeries_le f 0 r n

noncomputable def horizonCauchyRadius (n : ℕ) : ℝ := (n:ℝ)/((n:ℝ)+1)

theorem horizon_cauchy_radius_pos {n : ℕ} (hn : 1 ≤ n) : 0 < horizonCauchyRadius n := by
  have h : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  dsimp [horizonCauchyRadius]
  positivity

theorem horizon_cauchy_radius_lt_one (n : ℕ) : horizonCauchyRadius n < 1 := by
  dsimp [horizonCauchyRadius]
  exact (div_lt_one (by positivity)).mpr (by linarith)

/-- The chosen radius costs a bounded exponential factor, not a power of n. -/
theorem horizon_cauchy_radius_inverse_power {n : ℕ} (hn : 1 ≤ n) :
    (horizonCauchyRadius n)⁻¹^n ≤ exp 1 := by
  have hnR : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : (n:ℝ) ≠ 0 := by linarith
  have he : (horizonCauchyRadius n)⁻¹ = 1+1/(n:ℝ) := by
    dsimp [horizonCauchyRadius]
    field_simp
  rw [he]
  have hb : 1+1/(n:ℝ) ≤ exp (1/(n:ℝ)) := by linarith [add_one_le_exp (1/(n:ℝ))]
  calc
    _ ≤ (exp (1/(n:ℝ)))^n := pow_le_pow_left₀ (by positivity) hb n
    _ = exp 1 := by
      rw [← exp_nat_mul]
      congr 1
      field_simp

theorem horizon_cauchy_radius_sqrt_gap (n : ℕ) :
    (sqrt (1-horizonCauchyRadius n))⁻¹ = sqrt ((n:ℝ)+1) := by
  have hg : 1-horizonCauchyRadius n = 1/((n:ℝ)+1) := by
    dsimp [horizonCauchyRadius]
    field_simp
  rw [hg, sqrt_div zero_le_one, sqrt_one, one_div, inv_inv]

/-- Sharp square-root coefficient growth from a primitive weighted function bound.
No coefficient estimate is among the hypotheses. -/
theorem horizon_weighted_taylor_bound {f : ℂ → ℂ} {C : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1)) (hC : 0 ≤ C)
    (hb : ∀ z : ℂ, ‖z‖ < 1 → ‖1-z‖*sqrt ‖1-z‖*‖f z‖ ≤ C)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖horizonTaylorCoefficient f n‖ ≤ 64*exp 1*C*sqrt (n:ℝ) := by
  let r := horizonCauchyRadius n
  have hr : 0 < r := horizon_cauchy_radius_pos hn
  have hr1 : r < 1 := horizon_cauchy_radius_lt_one n
  have hbnd := horizon_weighted_angular_norm hf hC hb hr.le hr1
  have hcoeff := horizon_taylor_average_bound hf hr hr1 n
  have hp := horizon_cauchy_radius_inverse_power hn
  have hpi : (2*π)⁻¹ ≤ (1:ℝ) := by
    rw [inv_eq_one_div]
    exact (div_le_iff₀ two_pi_pos).mpr (by linarith [two_le_pi])
  have hstep : sqrt ((n:ℝ)+1) ≤ 2*sqrt (n:ℝ) := by
    have hnR : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
    nlinarith [sq_sqrt (Nat.cast_nonneg n), sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity)]
  have hgap := horizon_cauchy_radius_sqrt_gap n
  calc
    _ ≤ ((2*π)⁻¹*(32*C/sqrt (1-r)))*(r⁻¹)^n :=
      hcoeff.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbnd (by positivity)) (by positivity))
    _ ≤ ((2*π)⁻¹*(32*C/sqrt (1-r)))*exp 1 :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ (32*C/sqrt (1-r))*exp 1 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (by positivity) hpi) (exp_pos 1).le
    _ = (32*exp 1*C)*sqrt ((n:ℝ)+1) := by
      dsimp [r]
      rw [div_eq_mul_inv, hgap]
      ring
    _ ≤ (32*exp 1*C)*(2*sqrt (n:ℝ)) := mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = _ := by ring

end RWZ
