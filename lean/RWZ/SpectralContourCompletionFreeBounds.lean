import RWZ.SpectralContourCompletionFreeGerm
import RWZ.SpectralContourCompletionRectangleIntegralBounds

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

theorem free_time_scalar_norm (τ : ℝ) (k : ℂ) :
    ‖freeTimeScalar τ k‖=Real.exp (k.im*τ)/(2*‖k‖) := by
  unfold freeTimeScalar
  rw [norm_div,Complex.norm_exp,norm_mul,norm_mul]
  norm_num only [Complex.norm_ofNat,Complex.norm_I,mul_one]
  congr 2
  simp [Complex.mul_re,Complex.mul_im]

theorem free_time_scalar_norm_bound (τ : ℝ) {R : ℝ} (hR : 0<R)
    {k : ℂ} (hk : R≤‖k‖) :
    ‖freeTimeScalar τ k‖≤(1/(2*R))*Real.exp (k.im*τ) := by
  rw [free_time_scalar_norm]
  have hn : 0<‖k‖ := hR.trans_le hk
  calc
    _≤Real.exp (k.im*τ)/(2*R) := div_le_div_of_nonneg_left (Real.exp_pos _).le
      (by positivity) (by linarith)
    _=_ := by ring

theorem free_time_horizontal_continuous (τ : ℝ) {y : ℝ} (hy : y≠0) :
    Continuous (fun x : ℝ => freeTimeScalar τ (point 1 x y)) := by
  have hInv : Continuous (fun x : ℝ => (point 1 x y)⁻¹) := by
    simpa only [sub_zero] using horizontal_inverse_continuous (0:ℂ) hy
  have he : Continuous (fun x : ℝ => Complex.exp (-I*(point 1 x y)*(τ:ℂ))) := by
    unfold point;fun_prop
  convert (he.mul hInv).mul (continuous_const : Continuous (fun _ : ℝ => (1/(2*I):ℂ))) using 1
  funext x
  unfold freeTimeScalar
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul]
  ring

theorem free_time_vertical_continuous (τ : ℝ) {x : ℝ} (hx : x≠0) :
    Continuous (fun y : ℝ => freeTimeScalar τ (point 1 x y)) := by
  have hInv : Continuous (fun y : ℝ => (point 1 x y)⁻¹) := by
    simpa only [sub_zero] using vertical_inverse_continuous (0:ℂ) hx
  have he : Continuous (fun y : ℝ => Complex.exp (-I*(point 1 x y)*(τ:ℂ))) := by
    unfold point;fun_prop
  convert (he.mul hInv).mul (continuous_const : Continuous (fun _ : ℝ => (1/(2*I):ℂ))) using 1
  funext y
  unfold freeTimeScalar
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul]
  ring

/-- Bound for the WHOLE vertical edge, including its finite positive
height. Exponential decay is integrated before taking the radius limit. -/
theorem free_time_vertical_bound {τ R c : ℝ} (hτ : 0<τ) (hR : 0<R)
    (hc : 0<c) {x : ℝ} (hx : |x|=R) :
    ‖∫ y in -R..c,freeTimeScalar τ (point 1 x y)‖≤
      (1/(2*R))*Real.exp (τ*c)/τ := by
  have hxn : x≠0 := by intro he;rw [he,abs_zero] at hx;linarith
  have hi : IntervalIntegrable (fun y => freeTimeScalar τ (point 1 x y)) volume (-R) c :=
    (free_time_vertical_continuous τ hxn).intervalIntegrable (-R) c
  have hm : Continuous (fun y : ℝ => (1/(2*R))*Real.exp (τ*y)) := by fun_prop
  have hb (y : ℝ) : ‖freeTimeScalar τ (point 1 x y)‖≤(1/(2*R))*Real.exp (τ*y) := by
    have hh : R≤‖point 1 x y‖ := by
      simpa [point,hx] using Complex.abs_re_le_norm (point 1 x y)
    simpa [point,mul_comm] using free_time_scalar_norm_bound τ hR hh
  have hExp : (∫ y in -R..c,Real.exp (τ*y))≤Real.exp (τ*c)/τ := by
    have hd (y : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (τ*y)/τ) (Real.exp (τ*y)) y := by
      convert ((((hasDerivAt_id y).const_mul τ).exp).div_const τ) using 1
      field_simp [hτ.ne']
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
      ((by fun_prop : Continuous (fun y : ℝ => Real.exp (τ*y))).intervalIntegrable (-R) c)
    rw [he]
    have hp : 0≤Real.exp (τ*(-R))/τ := by positivity
    linarith
  calc
    _≤∫ y in -R..c,‖freeTimeScalar τ (point 1 x y)‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _≤∫ y in -R..c,(1/(2*R))*Real.exp (τ*y) :=
      intervalIntegral.integral_mono_on (by linarith) hi.norm (hm.intervalIntegrable (-R) c) (fun y _ => hb y)
    _=(1/(2*R))*(∫ y in -R..c,Real.exp (τ*y)) := intervalIntegral.integral_const_mul _ _
    _≤(1/(2*R))*(Real.exp (τ*c)/τ) := mul_le_mul_of_nonneg_left hExp (by positivity)
    _=_ := by ring

theorem free_time_bottom_bound (τ : ℝ) {R : ℝ} (hR : 0<R) :
    ‖∫ x in -R..R,freeTimeScalar τ (point 1 x (-R))‖≤Real.exp (-(τ*R)) := by
  have hb (x : ℝ) : ‖freeTimeScalar τ (point 1 x (-R))‖≤
      (1/(2*R))*Real.exp (-(τ*R)) := by
    have hh : R≤‖point 1 x (-R)‖ := by
      simpa [point,abs_of_pos hR] using Complex.abs_im_le_norm (point 1 x (-R))
    simpa [point,neg_mul,mul_comm] using free_time_scalar_norm_bound τ hR hh
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (a:= -R) (b:=R) (fun x _ => hb x)
  apply he.trans_eq
  rw [show R-(-R)=2*R by ring,abs_of_pos (by positivity : 0<2*R)]
  field_simp

end RWZ.SpectralContourCompletion
