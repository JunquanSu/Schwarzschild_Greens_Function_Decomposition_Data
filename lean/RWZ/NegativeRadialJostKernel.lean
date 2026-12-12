import RWZ.NegativeRadialJostGeometry
import Mathlib.Analysis.SpecialFunctions.Exp

namespace RWZ.NegativeRadialJost
open Complex

noncomputable def damping (N : ℕ) (r : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-(N:ℂ)*(t:ℂ))*((1-r+(t:ℂ))/(1-r))^N

noncomputable def kernel (N : ℕ) (r : ℂ) (t : ℝ) : ℂ :=
  (1-damping N r t)/(N:ℂ)

theorem phase_exp (N : ℕ) {r : ℂ} (hr : r.re<0) :
    Complex.exp ((N:ℂ)*phase r)=Complex.exp ((N:ℂ)*r)*(1-r)^N := by
  rw [phase,mul_add,Complex.exp_add]
  simp only [Complex.exp_nat_mul]
  rw [Complex.exp_log]
  intro h
  have hh := congrArg Complex.re h
  simp only [sub_re,one_re,zero_re] at hh
  linarith

theorem ratio_bound {r : ℂ} (hr : r.re<0) {t : ℝ} (ht : 0≤t) :
    ‖(1-r+(t:ℂ))/(1-r)‖≤1+t := by
  have hl : 1≤‖1-r‖ := by simpa using one_sub_norm_lower (A:=0) (by simpa using hr)
  have hp : 0<‖1-r‖ := lt_of_lt_of_le zero_lt_one hl
  rw [norm_div]
  apply (div_le_div_of_nonneg_right (norm_add_le _ _) hp.le).trans
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
  apply (div_le_iff₀ hp).mpr
  nlinarith [mul_le_mul_of_nonneg_left hl ht]

theorem damping_bound (N : ℕ) {r : ℂ} (hr : r.re<0) {t : ℝ} (ht : 0≤t) :
    ‖damping N r t‖≤1 := by
  have he : ‖Complex.exp (-(N:ℂ)*(t:ℂ))‖=Real.exp (-(N:ℝ)*t) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re]
  calc
    _ = Real.exp (-(N:ℝ)*t)*‖(1-r+(t:ℂ))/(1-r)‖^N := by
      rw [damping,norm_mul,norm_pow,he]
    _ ≤ Real.exp (-(N:ℝ)*t)*(Real.exp t)^N := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      exact pow_le_pow_left₀ (norm_nonneg _) ((ratio_bound hr ht).trans (by
        simpa [add_comm] using Real.add_one_le_exp t)) N
    _ = 1 := by rw [←Real.exp_nat_mul,←Real.exp_add];simp

theorem kernel_bound {N : ℕ} (hN : 0<N) {r : ℂ} (hr : r.re<0)
    {t : ℝ} (ht : 0≤t) : ‖kernel N r t‖≤2/(N:ℝ) := by
  rw [kernel,norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (le_of_lt (Nat.cast_pos.mpr hN))
  exact (norm_sub_le (1:ℂ) _).trans (by
    simp only [norm_one]
    linarith [damping_bound N hr ht])

theorem damping_analytic (N : ℕ) (t : ℝ) {r : ℂ} (hr : r.re<0) :
    AnalyticAt ℂ (fun r=>damping N r t) r := by
  have hn : 1-r≠0 := by
    intro he
    have hh := congrArg Complex.re he
    simp only [sub_re,one_re,zero_re] at hh
    linarith
  exact analyticAt_const.mul (((analyticAt_const.sub analyticAt_id).add analyticAt_const).div
    (analyticAt_const.sub analyticAt_id) hn |>.pow N)

theorem kernel_analytic (N : ℕ) (t : ℝ) {r : ℂ} (hr : r.re<0) :
    AnalyticAt ℂ (fun r=>kernel N r t) r :=
  by
    simpa only [kernel,div_eq_mul_inv] using
      (analyticAt_const.sub (damping_analytic N t hr)).mul
        (show AnalyticAt ℂ (fun _ : ℂ => (N:ℂ)⁻¹) r from analyticAt_const)

theorem damping_continuous (N : ℕ) (r : ℂ) :
    Continuous (damping N r) := by
  unfold damping
  fun_prop

theorem kernel_continuous (N : ℕ) (r : ℂ) : Continuous (kernel N r) := by
  unfold kernel damping
  fun_prop

theorem measure_analytic (L : ℝ) {r : ℂ} (hr : r≠0) :
    AnalyticAt ℂ (measureCoefficient L) r :=
  ((analyticAt_const.mul analyticAt_id).sub analyticAt_const).div
    (analyticAt_id.pow 3) (pow_ne_zero 3 hr)

theorem measure_split (L : ℝ) {r : ℂ} (hr : r≠0) :
    measureCoefficient L r=(L:ℂ)/r^2-3/r^3 := by
  unfold measureCoefficient
  field_simp
  ring

theorem measure_norm_bound {L : ℝ} (hL : 0≤L) {r : ℂ} (hr : 1≤‖r‖) :
    ‖measureCoefficient L r‖≤(L+3)/‖r‖^2 := by
  have hp : 0<‖r‖ := lt_of_lt_of_le zero_lt_one hr
  rw [measure_split L (norm_pos_iff.mp hp)]
  apply (norm_sub_le _ _).trans
  simp only [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hL,
    norm_ofNat]
  have ht : 3/‖r‖^3≤3/‖r‖^2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by
      calc
        ‖r‖^2=‖r‖^2*1 := by ring
        _ ≤ ‖r‖^2*‖r‖ := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = ‖r‖^3 := by ring)
  calc
    _ ≤ L/‖r‖^2+3/‖r‖^2 := add_le_add_left ht _
    _ = _ := by ring

theorem measure_shift_bound {L A t : ℝ} (hL : 0≤L) (hA : 1≤A)
    {r : ℂ} (hr : r.re< -A) (ht : 0≤t) :
    ‖measureCoefficient L (r-(t:ℂ))‖≤(L+3)/(A+t)^2 := by
  have hh := shifted_norm_lower hr (t:=t)
  have htA : 0<A+t := by linarith
  apply (measure_norm_bound hL (by linarith)).trans
  exact div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos htA)
    (pow_le_pow_left₀ htA.le hh 2)

end RWZ.NegativeRadialJost
