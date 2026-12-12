import RWZ.PhysicalHorizon

/-! Complex damping uses k=i*z and the physical wave exp(z*X).
The denominator is 2*z: |1-exp(-2*z*t)|<=2 gives the requested
operator bound Q/|z|, without a false complex numerator bound by one.
The existing real Horizon* modules and Born integral APIs were inspected;
their positivity-dependent kernel must be extended, not assumed complex. -/
namespace RWZ
open Set MeasureTheory Filter
open scoped Topology

noncomputable def complexHorizonKernel (z : ℂ) (X u : ℝ) : ℂ :=
  (1 - Complex.exp (-2*z*(max (X-u) 0 : ℝ))) / (2*z)

theorem complex_horizon_kernel_continuous_left (z : ℂ) (u : ℝ) :
    Continuous (fun X => complexHorizonKernel z X u) := by
  unfold complexHorizonKernel
  fun_prop

theorem complex_horizon_kernel_continuous_right (z : ℂ) (X : ℝ) :
    Continuous (fun u => complexHorizonKernel z X u) := by
  unfold complexHorizonKernel
  fun_prop

theorem complex_horizon_kernel_left (z : ℂ) {X u : ℝ} (hu : u ≤ X) :
    complexHorizonKernel z X u = (1-Complex.exp (-2*z*(X-u : ℝ)))/(2*z) := by
  simp [complexHorizonKernel, max_eq_left (sub_nonneg.mpr hu)]

theorem complex_horizon_kernel_right (z : ℂ) {X u : ℝ} (hu : X ≤ u) :
    complexHorizonKernel z X u = 0 := by
  simp [complexHorizonKernel, max_eq_right (sub_nonpos.mpr hu)]

theorem complex_horizon_damping_bound {z : ℂ} (hz : 0 ≤ z.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.exp (-2*z*(t : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp]
  apply Real.exp_le_one_iff.mpr
  norm_num [Complex.mul_re]
  nlinarith

theorem complex_horizon_kernel_bound {z : ℂ} (hz : 0 ≤ z.re) (hz0 : z ≠ 0)
    (X u : ℝ) : ‖complexHorizonKernel z X u‖ ≤ 1/‖z‖ := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have he := complex_horizon_damping_bound hz (le_max_right (X-u) 0)
  have hb : ‖1-Complex.exp (-2*z*(max (X-u) 0 : ℝ))‖ ≤ 2 := by
    calc
      _ ≤ ‖(1:ℂ)‖+‖Complex.exp (-2*z*(max (X-u) 0 : ℝ))‖ := norm_sub_le _ _
      _ ≤ 2 := by simpa only [norm_one] using (show 1+‖Complex.exp (-2*z*(max (X-u) 0 : ℝ))‖ ≤ 2 by linarith)
  calc
    _ = ‖1-Complex.exp (-2*z*(max (X-u) 0 : ℝ))‖/(2*‖z‖) := by
      unfold complexHorizonKernel
      rw [norm_div, norm_mul]
      norm_num
    _ ≤ 2/(2*‖z‖) := div_le_div_of_nonneg_right hb (by positivity)
    _ = 1/‖z‖ := by field_simp

theorem complex_horizon_operator_control {z : ℂ} {A : ℝ} {V : ℝ → ℝ} {f : ℝ → ℂ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hA : 0 ≤ A) (hV : Integrable V)
    (hf : Continuous f) (hb : ∀ u, ‖f u‖ ≤ A) :
    (∀ X, Integrable (fun u => complexHorizonKernel z X u*(V u:ℂ)*f u) ∧
      ‖∫ u, complexHorizonKernel z X u*(V u:ℂ)*f u‖ ≤ (A/‖z‖)*potentialMass V) ∧
    Continuous (fun X => ∫ u, complexHorizonKernel z X u*(V u:ℂ)*f u) := by
  have hm (X : ℝ) : AEStronglyMeasurable (fun u => complexHorizonKernel z X u*(V u:ℂ)*f u) :=
    (((complex_horizon_kernel_continuous_right z X).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hV.aestronglyMeasurable)).mul hf.aestronglyMeasurable)
  have hbound (X u : ℝ) : ‖complexHorizonKernel z X u*(V u:ℂ)*f u‖ ≤ (A/‖z‖)*|V u| := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ ((1/‖z‖)*|V u|)*A := mul_le_mul
        (mul_le_mul_of_nonneg_right (complex_horizon_kernel_bound hz hz0 X u) (abs_nonneg _))
        (hb u) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hmajor : Integrable (fun u => (A/‖z‖)*|V u|) := hV.abs.const_mul _
  have hi (X : ℝ) : Integrable (fun u => complexHorizonKernel z X u*(V u:ℂ)*f u) :=
    hmajor.mono' (hm X) (Eventually.of_forall (hbound X))
  constructor
  · intro X
    refine ⟨hi X, ?_⟩
    calc
      _ ≤ ∫ u, ‖complexHorizonKernel z X u*(V u:ℂ)*f u‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u, (A/‖z‖)*|V u| := integral_mono (hi X).norm hmajor (hbound X)
      _ = _ := integral_const_mul _ _
  · apply continuous_of_dominated hm (fun X => Eventually.of_forall (hbound X)) hmajor
    exact Eventually.of_forall (fun u => (complex_horizon_kernel_continuous_left z u).mul continuous_const |>.mul continuous_const)
end RWZ
