import RWZ.LowFrequencyBranchFirstClosedRealInfinity

namespace RWZ.LowFrequencyBranchFirst.FreePath
open Set Filter MeasureTheory
open scoped Topology

/-- A common infinity constant for the SAME primitive along every
RHP path tending to infinity, including paths approaching either
imaginary boundary. The constant is constructed from a genuine real
derivative integral; no bankwise constant is a premise. -/
theorem actual_closed_primitive_path_limit (ell : ℕ) {ι : Type*} {l : Filter ι}
    {w : ι→ℂ} (hw : ∀ᶠ i in l,0<(w i).re)
    (hn : Tendsto (fun i => ‖w i‖) l atTop) :
    Tendsto (fun i => closedPrimitive ell (w i)) l (𝓝 (closedInfinity ell)) := by
  obtain ⟨C,_hC,hbound⟩ := actual_closed_primitive_radial_comparison ell
  have hi : Tendsto (fun i => C/‖w i‖^2) l (𝓝 0) := by
    have hh := ((tendsto_inv_atTop_zero.comp hn).pow 2).const_mul C
    simpa only [zero_pow (by decide : (2:ℕ)≠0),mul_zero,inv_pow,div_eq_mul_inv,Function.comp_def] using hh
  have hb : ∀ᶠ i in l,‖closedPrimitive ell (w i)-closedPrimitive ell (‖w i‖:ℂ)‖≤C/‖w i‖^2 := by
    filter_upwards [hw,hn.eventually_ge_atTop (2:ℝ)] with i hi hn
    exact hbound _ hi hn
  have he : Tendsto (fun i => closedPrimitive ell (w i)-closedPrimitive ell (‖w i‖:ℂ)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall (fun i => norm_nonneg _)) hb hi
  have hr := (actual_closed_primitive_real_limit ell).comp hn
  have hs := he.add hr
  simpa only [zero_add,Function.comp_def,sub_add_cancel] using hs

theorem actual_scaled_primitive_limit (ell : ℕ) {ν A σ : ℝ}
    (hA : 0<A) (hσ : σ=1 ∨ σ= -1) (hν : 0<ν) :
    Tendsto (scaledClosedPrimitive ell ν A σ) atTop (𝓝 (-(ν:ℂ)*closedInfinity ell)) := by
  obtain ⟨U,_hU,hcurve⟩ := actual_scaled_curve_right A hA
  have hw : ∀ᶠ u : ℝ in atTop,0<(-(ν:ℂ)*exteriorAnalyticRho (exteriorRayPoint A 0 σ u)).re := by
    filter_upwards [eventually_ge_atTop U] with u hu
    exact hcurve σ hσ ν hν u hu
  obtain ⟨c,C,hc,_hC,hgeom⟩ := spherical_sheet_actual_radial_comparable A hA
  have hn : Tendsto (fun u : ℝ => ‖-(ν:ℂ)*exteriorAnalyticRho (exteriorRayPoint A 0 σ u)‖) atTop atTop := by
    have hsrc : Tendsto (fun u : ℝ => ν*c*(1+u)) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos (mul_pos hν hc)).2 (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    refine tendsto_atTop_mono' atTop ?_ hsrc
    filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    have him : |(exteriorRayPoint A 0 σ u).im|=u := by
      rcases hσ with rfl|rfl <;> simp [exteriorRayPoint,abs_of_nonneg hu]
    have hh := (hgeom (exteriorRayPoint A 0 σ u) (by simp [exterior_ray_re])).1
    rw [him] at hh
    simpa only [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hν,mul_assoc] using
      mul_le_mul_of_nonneg_left hh hν.le
  exact (actual_closed_primitive_path_limit ell hw hn).const_mul (-(ν:ℂ))

end RWZ.LowFrequencyBranchFirst.FreePath
