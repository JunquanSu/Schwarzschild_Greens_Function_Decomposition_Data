import RWZ.SpectralContourCompletionRectanglePaths

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

theorem rectangle_real_exp_integral {δ R : ℝ} (hδ : 0<δ) (_hR : 0≤R) :
    (∫ y in -R..(0:ℝ),Real.exp (δ*y))≤1/δ := by
  have hd (y : ℝ) : HasDerivAt (fun x : ℝ => Real.exp (δ*x)/δ) (Real.exp (δ*y)) y := by
    have hh := (((hasDerivAt_id y).const_mul δ).exp).div_const δ
    convert hh using 1
    field_simp [hδ.ne']
  have hc : Continuous (fun y : ℝ => Real.exp (δ*y)) := by fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => hd y) (hc.intervalIntegrable (-R) 0)
  have he' : (∫ y in -R..(0:ℝ),Real.exp (δ*y))=1/δ-Real.exp (δ*(-R))/δ := by
    simpa only [mul_zero,Real.exp_zero] using he
  rw [he']
  have hp : 0≤Real.exp (δ*(-R))/δ := div_nonneg (Real.exp_pos _).le hδ.le
  linarith

/-- Finite weighted vertical estimate with genuine ordinary integrals;
the exponential weight is integrated, not replaced by its supremum. -/
theorem rectangle_vertical_integral_bound (f : ℝ→ℂ) {δ D R : ℝ}
    (hδ : 0<δ) (hD : 0≤D) (hR : 0≤R)
    (hi : IntervalIntegrable f volume (-R) 0)
    (hb : ∀ y∈Icc (-R) 0,‖f y‖≤D*Real.exp (δ*y)) :
    ‖∫ y in -R..(0:ℝ),f y‖≤D/δ := by
  have hab : -R≤(0:ℝ) := by linarith
  have hc : Continuous (fun y : ℝ => D*Real.exp (δ*y)) := by fun_prop
  calc
    _≤∫ y in -R..(0:ℝ),‖f y‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _≤∫ y in -R..(0:ℝ),D*Real.exp (δ*y) :=
      intervalIntegral.integral_mono_on hab hi.norm (hc.intervalIntegrable (-R) 0) hb
    _=D*(∫ y in -R..(0:ℝ),Real.exp (δ*y)) := intervalIntegral.integral_const_mul D _
    _≤D/δ := by simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left (rectangle_real_exp_integral hδ hR) hD

theorem rectangle_bottom_integral_bound (f : ℝ→ℂ) {C δ R : ℝ} (hR : 0<R)
    (hb : ∀ x∈Icc 0 R,‖f x‖≤C/R*Real.exp (-(δ*R))) :
    ‖∫ x in (0:ℝ)..R,f x‖≤C*Real.exp (-(δ*R)) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => hb x (by
    rw [uIoc_of_le hR.le] at hx
    exact ⟨hx.1.le,hx.2⟩))
  apply h.trans_eq
  rw [sub_zero,abs_of_pos hR]
  field_simp

end RWZ.SpectralContourCompletion
