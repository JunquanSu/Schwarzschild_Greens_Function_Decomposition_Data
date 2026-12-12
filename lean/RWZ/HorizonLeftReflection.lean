import RWZ.HorizonLeftReflectionArc

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

theorem horizon_left_circle_radius_atTop :
    Tendsto (fun n : ℕ => (n:ℝ)/2+1/8) atTop atTop := by
  have hh : Tendsto (fun n : ℕ => (n:ℝ)/2) atTop atTop :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).atTop_div_const (by norm_num)
  exact tendsto_atTop_add_const_right atTop (1/8) hh

/-- The actual left reflected upper arc is genuinely integrable at all
sufficiently high common circles and its ABSOLUTE integral tends to zero.
No primitive reflection/WKB estimate or contour integrability is assumed. -/
theorem horizon_left_reflected_absolute_arc_vanishes (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    (hVi : Integrable d.V) (T X Y : ℝ) (hT : T < -(X+Y)) :
    (∀ᶠ n : ℕ in atTop, IntervalIntegrable (horizonLeftReflectedDensity d n T X Y) volume 0 π) ∧
      Tendsto (fun n : ℕ => ∫ θ in (0:ℝ)..π, ‖horizonLeftReflectedDensity d n T X Y θ‖)
        atTop (𝓝 0) := by
  let A := (T+X+Y)/4
  have hA : A < 0 := by dsimp [A]; linarith
  have hgap : T+X+Y ≤ 2*A := by dsimp [A]; linarith
  have he : ∀ᶠ n : ℕ in atTop,
      max 1 (horizonOutUniformError W A) ≤ (n:ℝ)/2+1/8 ∧
        4*potentialMass d.V ≤ (n:ℝ)/2+1/8 := by
    filter_upwards [horizon_left_circle_radius_atTop.eventually_ge_atTop
      (max (max 1 (horizonOutUniformError W A)) (4*potentialMass d.V))] with n hn
    exact ⟨(le_max_left _ _).trans hn,(le_max_right _ _).trans hn⟩
  constructor
  · filter_upwards [he] with n hn
    exact horizon_left_density_intervalIntegrable d W hW hdw hVi A hA n hn.1 hn.2 T X Y hgap
  · have hlim := horizon_left_circle_radius_atTop.const_div_atTop
      (π*horizonLeftReflectionConstant d W A)
    apply _root_.squeeze_zero' (Eventually.of_forall (fun n =>
      intervalIntegral.integral_nonneg pi_pos.le (fun θ _ => norm_nonneg _))) _ hlim
    filter_upwards [he] with n hn
    exact horizon_left_absolute_arc_bound d W hW hdw hVi A hA n hn.1 hn.2 T X Y hgap

theorem horizon_left_reflected_arc_vanishes (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    (hVi : Integrable d.V) (T X Y : ℝ) (hT : T < -(X+Y)) :
    Tendsto (fun n : ℕ => ∫ θ in (0:ℝ)..π, horizonLeftReflectedDensity d n T X Y θ)
      atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  apply _root_.squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _))
    (Eventually.of_forall (fun n => intervalIntegral.norm_integral_le_integral_norm pi_pos.le))
    (horizon_left_reflected_absolute_arc_vanishes d W hW hdw hVi T X Y hT).2

/-- Actual RW physical left reflected upper arc, for every gravitational
multipole L=ell(ell+1)>=6 and every real source/observer. -/
theorem horizon_rw_left_reflected_upper_arc (L : ℝ) (hL : 6 ≤ L)
    (T X Y : ℝ) (hT : T < -(X+Y)) :
    (∀ᶠ n : ℕ in atTop, IntervalIntegrable
      (horizonLeftReflectedDensity (physicalRWExpansion L) n T X Y) volume 0 π) ∧
    Tendsto (fun n : ℕ => ∫ θ in (0:ℝ)..π,
      ‖horizonLeftReflectedDensity (physicalRWExpansion L) n T X Y θ‖) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ∫ θ in (0:ℝ)..π,
      horizonLeftReflectedDensity (physicalRWExpansion L) n T X Y θ) atTop (𝓝 0) := by
  have ha := horizon_left_reflected_absolute_arc_vanishes (physicalRWExpansion L) (physicalComplexRW L)
    (physical_complex_rw_analytic L) rfl (physical_rw_integrable hL) T X Y hT
  exact ⟨ha.1,ha.2,horizon_left_reflected_arc_vanishes (physicalRWExpansion L) (physicalComplexRW L)
    (physical_complex_rw_analytic L) rfl (physical_rw_integrable hL) T X Y hT⟩

/-- Actual Zerilli physical left reflected upper arc, with all analytic,
normalization and integral interfaces instantiated for lambda>=2. -/
theorem horizon_zerilli_left_reflected_upper_arc (lam : ℝ) (hlam : 2 ≤ lam)
    (T X Y : ℝ) (hT : T < -(X+Y)) :
    (∀ᶠ n : ℕ in atTop, IntervalIntegrable
      (horizonLeftReflectedDensity (physicalZerilliExpansion lam hlam) n T X Y) volume 0 π) ∧
    Tendsto (fun n : ℕ => ∫ θ in (0:ℝ)..π,
      ‖horizonLeftReflectedDensity (physicalZerilliExpansion lam hlam) n T X Y θ‖) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ∫ θ in (0:ℝ)..π,
      horizonLeftReflectedDensity (physicalZerilliExpansion lam hlam) n T X Y θ) atTop (𝓝 0) := by
  have ha := horizon_left_reflected_absolute_arc_vanishes (physicalZerilliExpansion lam hlam)
    (physicalComplexZerilli lam) (physical_complex_zerilli_analytic (by linarith)) rfl
    (physical_zerilli_integrable hlam) T X Y hT
  exact ⟨ha.1,ha.2,horizon_left_reflected_arc_vanishes (physicalZerilliExpansion lam hlam)
    (physicalComplexZerilli lam) (physical_complex_zerilli_analytic (by linarith)) rfl
    (physical_zerilli_integrable hlam) T X Y hT⟩

end RWZ
