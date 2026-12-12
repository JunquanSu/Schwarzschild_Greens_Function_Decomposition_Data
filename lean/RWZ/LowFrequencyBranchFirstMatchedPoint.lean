import RWZ.LowFrequencyBranchFirstSpatialForcingFinitePart

namespace RWZ.LowFrequencyBranchFirst.Matched
open Set Filter
open scoped Topology

noncomputable def frequency (R : ℝ) : ℝ := 1/R^3
noncomputable def laplace (R : ℝ) : ℂ := -(frequency R:ℂ)
noncomputable def radius (A σ R : ℝ) : ℂ :=
  exteriorAnalyticRho (exteriorRayPoint A 0 σ (R^2))
noncomputable def point (A σ R : ℝ) : ℂ := laplace R*radius A σ R

theorem actual_scale_limit (C : ℝ) :
    Tendsto (fun R : ℝ => C*(1+R^2)/R^3) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h3 : Tendsto (fun R : ℝ => (R⁻¹)^3) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : 3≠0)] using h1.pow 3
  have hh := (h3.add h1).const_mul C
  simp only [add_zero,mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  field_simp [hR.ne']
  ring

/-- Actual scaled radius tends to zero at the SAME matching scale;
the complex point is not assigned to an abstract small parameter. -/
theorem actual_point_zero {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    Tendsto (point A σ) atTop (𝓝 0) := by
  obtain ⟨c,C,_hc,hC,hgeom⟩ := spherical_sheet_actual_radial_comparable A hA
  have hb : ∀ᶠ R : ℝ in atTop,‖point A σ R‖≤C*(1+R^2)/R^3 := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
    have hRp : 0<R := by linarith
    have hν : 0<frequency R := by dsimp [frequency];positivity
    have him : |(exteriorRayPoint A 0 σ (R^2)).im|=R^2 := by
      rcases hσ with rfl|rfl <;> simp only [exterior_ray_im,one_mul,neg_one_mul,abs_neg,abs_of_nonneg (sq_nonneg R)]
    have hr := (hgeom (exteriorRayPoint A 0 σ (R^2)) (by simp [exterior_ray_re])).2
    rw [him] at hr
    have hn : ‖laplace R‖=frequency R := by
      simp only [laplace,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hν]
    dsimp only [point]
    rw [norm_mul,hn]
    calc
      _ ≤ frequency R*(C*(1+R^2)) := mul_le_mul_of_nonneg_left hr hν.le
      _ = _ := by dsimp [frequency];ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall (fun R => norm_nonneg _)) hb (actual_scale_limit C)

theorem actual_point_right_eventually {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ R : ℝ in atTop,0<(point A σ R).re := by
  obtain ⟨U,_hU,hcurve⟩ := FreePath.actual_scaled_curve_right A hA
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_pow_atTop (by norm_num : 2≠0)).eventually (eventually_ge_atTop U)] with R hR hU
  exact hcurve σ hσ (frequency R) (by dsimp [frequency];positivity) (R^2) hU

theorem actual_point_log_eventually {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ R : ℝ in atTop,Complex.log (point A σ R)=
      (Real.log (frequency R):ℂ)+Complex.log (radius A σ R)-((σ*Real.pi:ℝ):ℂ)*Complex.I := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_pow_atTop (by norm_num : 2≠0)).eventually (eventually_ge_atTop (Real.pi+1))] with R hR hcut
  exact FreePath.actual_outer_log_dictionary hA hσ (by dsimp [frequency];positivity) hcut

end RWZ.LowFrequencyBranchFirst.Matched
