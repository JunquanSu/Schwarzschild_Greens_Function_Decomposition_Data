import RWZ.HorizonArcFrontBounds

namespace RWZ
open Real Filter Set MeasureTheory intervalIntegral
open scoped Topology

theorem horizon_arc_front_control_constant_signs :
    (∫ _θ in (0:ℝ)..π, (-(1/2:ℂ))) = -(π/2:ℂ) ∧
    (∫ _θ in (0:ℝ)..π, (1/2:ℂ)) = (π/2:ℂ) := by
  constructor <;> rw [horizon_arc_front_constant_integral] <;> ring

theorem horizon_arc_front_control_missing_half :
    (∫ _θ in (0:ℝ)..π, (1:ℂ)) ≠ (π/2:ℂ) := by
  rw [horizon_arc_front_constant_integral,mul_one]
  intro he
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  apply hπ
  linear_combination 2*he

/-- A planted uniform 1/R perturbation checks the integral-comparison engine
on an exact independently specified constant-in-angle model. -/
theorem horizon_arc_front_control_perturbed_model :
    Tendsto (fun j : ℕ => ∫ _θ in (0:ℝ)..π,
      (-(1/2:ℂ))+(1/goodRadius j:ℝ)) atTop (𝓝 (-(π/2:ℂ))) := by
  have ht := horizon_arc_front_integral_limit
    (f := fun j (_θ : ℝ) => (-(1/2:ℂ))+(1/goodRadius j:ℝ))
    (fun _ => intervalIntegrable_const) (-(1/2:ℂ)) (C := 1) (by
      intro j θ
      simp only [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs]
      rw [abs_of_nonneg (div_nonneg zero_le_one (good_radius_positive j).le)] )
  convert ht using 1 <;> ring

theorem horizon_arc_front_control_actual_pair (p : Parity) :
    Tendsto (fun j : ℕ => ∫ θ in (0:ℝ)..π,
      horizonArcDirectDensity p 2 (by norm_num) j 1 (-1) (-2) θ) atTop (𝓝 (-(π/2:ℂ))) ∧
    Tendsto (fun j : ℕ => ∫ θ in (0:ℝ)..π,
      horizonArcFrontUpperDensity p 2 (by norm_num) j 1 (-1) (-2) θ) atTop (𝓝 (π/2:ℂ)) := by
  have hd : |(-1:ℝ)-(-2)| = 1 := by norm_num
  constructor
  · simpa only [hd] using horizon_arc_front_direct_lower p 2 (by norm_num) (-1) (-2) (by norm_num) (by norm_num)
  · simpa only [hd] using horizon_arc_front_direct_upper p 2 (by norm_num) (-1) (-2) (by norm_num) (by norm_num)

theorem horizon_arc_front_control_actual_upper_strict (p : Parity) :
    Tendsto (fun j : ℕ => ∫ θ in (0:ℝ)..π,
      ‖horizonArcFrontUpperDensity p 2 (by norm_num) j (1/2) (-1) (-2) θ‖) atTop (𝓝 0) :=
  horizon_arc_front_direct_upper_absolute_vanishes p 2 (by norm_num) (1/2) (-1) (-2)
    (by norm_num) (by norm_num) (by norm_num)

/-- A proved endpoint limit, not a growing-envelope inference, excludes zero
at the actual lower front. No wrong-side conclusion is drawn. -/
theorem horizon_arc_front_control_lower_not_zero (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y : ℝ) (hX : X < 0) (hY : Y < 0) :
    ¬ Tendsto (fun j : ℕ => ∫ θ in (0:ℝ)..π,
      horizonArcDirectDensity p ell hell j |X-Y| X Y θ) atTop (𝓝 0) := by
  intro hzero
  have hne : (π/2:ℂ) ≠ 0 := div_ne_zero (by exact_mod_cast pi_ne_zero) (by norm_num)
  exact (neg_ne_zero.mpr hne) (tendsto_nhds_unique
    (horizon_arc_front_direct_lower p ell hell X Y hX hY) hzero)

theorem horizon_arc_front_control_upper_not_zero (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y : ℝ) (hX : X < 0) (hY : Y < 0) :
    ¬ Tendsto (fun j : ℕ => ∫ θ in (0:ℝ)..π,
      horizonArcFrontUpperDensity p ell hell j |X-Y| X Y θ) atTop (𝓝 0) := by
  intro hzero
  have hne : (π/2:ℂ) ≠ 0 := div_ne_zero (by exact_mod_cast pi_ne_zero) (by norm_num)
  exact hne (tendsto_nhds_unique (horizon_arc_front_direct_upper p ell hell X Y hX hY) hzero)

end RWZ
