import RWZ.HorizonLowerPropagationArc

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

/-- Actual LEFT direct lower contour, on the same common circles used by
the upper/mode packets. The statement includes genuine eventual integral
existence and absolute convergence; no infinity-DOWN family is assumed. -/
theorem horizon_lower_left_direct_arc (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    (hVi : Integrable d.V) (T X Y : ℝ) (hT : max |X-Y| (X+Y) < T) :
    (∀ᶠ n : ℕ in atTop, IntervalIntegrable (horizonLowerDirectDensity d n T X Y) volume 0 π) ∧
      Tendsto (fun n : ℕ => ∫ θ in (0:ℝ)..π, ‖horizonLowerDirectDensity d n T X Y θ‖) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => ∫ θ in (0:ℝ)..π, horizonLowerDirectDensity d n T X Y θ) atTop (𝓝 0) := by
  let A := -(T-max |X-Y| (X+Y))/4
  have hA : A < 0 := by dsimp [A]; linarith
  have hgap : 0 < T-max |X-Y| (X+Y)+2*A := by dsimp [A]; linarith
  have he : ∀ᶠ n : ℕ in atTop,
      max 1 (horizonOutUniformError W A) ≤ (n:ℝ)/2+1/8 ∧
        4*potentialMass d.V ≤ (n:ℝ)/2+1/8 := by
    filter_upwards [horizon_left_circle_radius_atTop.eventually_ge_atTop
      (max (max 1 (horizonOutUniformError W A)) (4*potentialMass d.V))] with n hn
    exact ⟨(le_max_left _ _).trans hn,(le_max_right _ _).trans hn⟩
  have hdi : ∀ᶠ n : ℕ in atTop, IntervalIntegrable (horizonLowerDirectDensity d n T X Y) volume 0 π := by
    filter_upwards [he] with n hn
    exact horizon_lower_direct_intervalIntegrable d W hW hdw hVi A hA n hn.1 hn.2 T X Y hgap.le
  have habs : Tendsto (fun n : ℕ => ∫ θ in (0:ℝ)..π, ‖horizonLowerDirectDensity d n T X Y θ‖) atTop (𝓝 0) := by
    have hlim := horizon_left_circle_radius_atTop.const_div_atTop
      (horizonLowerStateBound d W A*π/(T-max |X-Y| (X+Y)+2*A))
    apply _root_.squeeze_zero' (Eventually.of_forall (fun n =>
      intervalIntegral.integral_nonneg pi_pos.le (fun θ _ => norm_nonneg _))) _ hlim
    filter_upwards [he] with n hn
    exact horizon_lower_direct_absolute_arc_bound d W hW hdw hVi A hA n hn.1 hn.2 T X Y hgap
  refine ⟨hdi,habs,?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  exact _root_.squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _))
    (Eventually.of_forall (fun n => intervalIntegral.norm_integral_le_integral_norm pi_pos.le)) habs

theorem horizon_rw_lower_left_direct_arc (L : ℝ) (hL : 6 ≤ L)
    (T X Y : ℝ) (hT : max |X-Y| (X+Y) < T) :
    (∀ᶠ n : ℕ in atTop, IntervalIntegrable
      (horizonLowerDirectDensity (physicalRWExpansion L) n T X Y) volume 0 π) ∧
      Tendsto (fun n : ℕ => ∫ θ in (0:ℝ)..π,
        ‖horizonLowerDirectDensity (physicalRWExpansion L) n T X Y θ‖) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => ∫ θ in (0:ℝ)..π,
        horizonLowerDirectDensity (physicalRWExpansion L) n T X Y θ) atTop (𝓝 0) :=
  horizon_lower_left_direct_arc (physicalRWExpansion L) (physicalComplexRW L)
    (physical_complex_rw_analytic L) rfl (physical_rw_integrable hL) T X Y hT

theorem horizon_zerilli_lower_left_direct_arc (lam : ℝ) (hlam : 2 ≤ lam)
    (T X Y : ℝ) (hT : max |X-Y| (X+Y) < T) :
    (∀ᶠ n : ℕ in atTop, IntervalIntegrable
      (horizonLowerDirectDensity (physicalZerilliExpansion lam hlam) n T X Y) volume 0 π) ∧
      Tendsto (fun n : ℕ => ∫ θ in (0:ℝ)..π,
        ‖horizonLowerDirectDensity (physicalZerilliExpansion lam hlam) n T X Y θ‖) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => ∫ θ in (0:ℝ)..π,
        horizonLowerDirectDensity (physicalZerilliExpansion lam hlam) n T X Y θ) atTop (𝓝 0) :=
  horizon_lower_left_direct_arc (physicalZerilliExpansion lam hlam) (physicalComplexZerilli lam)
    (physical_complex_zerilli_analytic (by linarith)) rfl (physical_zerilli_integrable hlam) T X Y hT

end RWZ
