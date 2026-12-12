import RWZ.LambertLaurent

/-! Actual local radial potential estimates, without the horizon-disk
restriction. The matching consumer must still identify its physical branch
and prove that it lies in this explicit local domain. -/
namespace RWZ
open Real Complex

noncomputable def criticalSourceZ (ρ : ℂ) : ℂ := (1-ρ)*Complex.exp ρ
noncomputable def criticalRWRemainder (L : ℝ) (ρ : ℂ) : ℂ :=
  complexRWPotential L ρ-(3/4:ℂ)*criticalSourceZ ρ/(1-criticalSourceZ ρ)^2

/-- The actual rational RW cancellation is valid for every complex radial
point in the punctured small disk, not just the horizon inverse image. -/
theorem critical_rw_cleared_bound (L : ℝ) (ρ : ℂ) (hne : ρ ≠ 0) (hρ : ‖ρ‖ ≤ 1/8) :
    ‖ρ^4*criticalRWRemainder L ρ‖ ≤ (|L+3|+|L|+123)*‖ρ‖ := by
  let g := lambertQuadratic ρ
  have hg : g ≠ 0 := by
    intro he
    have h := (lambert_quadratic_bounds ρ hρ).1
    change 1/4 ≤ ‖g‖ at h
    rw [he,norm_zero] at h
    norm_num at h
  have hq : 1-criticalSourceZ ρ = ρ^2*g := (lambert_quadratic_identity ρ).symm
  have hid : ρ^4*criticalRWRemainder L ρ =
      (ρ-1)*((L:ℂ)*ρ-3)-(3/4:ℂ)*criticalSourceZ ρ/g^2 := by
    unfold criticalRWRemainder complexRWPotential
    rw [hq]
    field_simp [hne,hg] <;> ring
  have hu : ‖(ρ-1)*((L:ℂ)*ρ-3)-4*(3/4:ℂ)‖ ≤ (|L+3|+|L|)*‖ρ‖ := by
    norm_num only
    exact rw_cleared_deviation L ρ (by linarith)
  have hc := lambert_laurent_cancellation hρ (add_nonneg (abs_nonneg _) (abs_nonneg _)) rfl hu
  rw [hid]
  norm_num at hc ⊢
  exact hc

theorem critical_rw_weighted_bound (L : ℝ) (ρ : ℂ) (hne : ρ ≠ 0) (hρ : ‖ρ‖ ≤ 1/8) :
    ‖1-criticalSourceZ ρ‖*sqrt ‖1-criticalSourceZ ρ‖*‖criticalRWRemainder L ρ‖ ≤
      |L+3|+|L|+123 := by
  have hs := (lambert_quadratic_norm_comparison ρ (criticalSourceZ ρ) hρ rfl).2
  apply lambert_weighted_from_cleared hne
    (show ‖1-criticalSourceZ ρ‖ ≤ ‖ρ‖^2 by nlinarith [sq_nonneg ‖ρ‖])
    (critical_rw_cleared_bound L ρ hne hρ)

noncomputable def criticalExpFactor (w : ℂ) : ℂ := Complex.exp w-w*lambertQuadratic w

theorem critical_exp_factor_identity (w : ℂ) :
    w*criticalExpFactor w = Complex.exp w-1 := by
  dsimp [criticalExpFactor]
  linear_combination -(lambert_quadratic_identity w)

theorem critical_exp_factor_error (w : ℂ) (hw : ‖w‖ ≤ 1/8) :
    ‖criticalExpFactor w-1‖ ≤ 3*‖w‖ := by
  have he := Complex.norm_exp_sub_one_le (show ‖w‖ ≤ 1 by linarith)
  have ha := (lambert_quadratic_bounds w hw).2
  have hi : criticalExpFactor w-1 = (Complex.exp w-1)-w*lambertQuadratic w := by
    dsimp [criticalExpFactor]
    ring
  rw [hi]
  calc
    _ ≤ ‖Complex.exp w-1‖+‖w*lambertQuadratic w‖ := norm_sub_le _ _
    _ ≤ 2*‖w‖+‖w‖*(3/4) := by
      rw [norm_mul]
      exact add_le_add he (mul_le_mul_of_nonneg_left ha (norm_nonneg w))
    _ ≤ _ := by nlinarith [norm_nonneg w]

theorem critical_exp_factor_bounds (w : ℂ) (hw : ‖w‖ ≤ 1/8) :
    1/2 ≤ ‖criticalExpFactor w‖ ∧ ‖criticalExpFactor w‖ ≤ 3/2 := by
  have he := critical_exp_factor_error w hw
  have hl := norm_sub_norm_le (1:ℂ) (criticalExpFactor w)
  have hu := norm_sub_norm_le (criticalExpFactor w) (1:ℂ)
  rw [norm_sub_rev (1:ℂ)] at hl
  norm_num at hl hu
  constructor <;> linarith

theorem critical_exp_norm_comparison (w : ℂ) (hw : ‖w‖ ≤ 1/8) :
    (1/2)*‖w‖ ≤ ‖1-Complex.exp w‖ ∧ ‖1-Complex.exp w‖ ≤ (3/2)*‖w‖ := by
  have hi : ‖1-Complex.exp w‖ = ‖w‖*‖criticalExpFactor w‖ := by
    rw [norm_sub_rev,←critical_exp_factor_identity,norm_mul]
  rw [hi]
  have hb := critical_exp_factor_bounds w hw
  constructor <;> nlinarith [norm_nonneg w]

theorem critical_counterterm_cleared (w : ℂ) (hne : w ≠ 0) (hw : ‖w‖ ≤ 1/8) :
    ‖w^2*(Complex.exp w/(1-Complex.exp w)^2-1/w^2)‖ ≤ 40*‖w‖ := by
  let E := criticalExpFactor w
  have hb := critical_exp_factor_bounds w hw
  have hE : E ≠ 0 := by
    intro he
    have hl : 1/2 ≤ ‖E‖ := hb.1
    rw [he,norm_zero] at hl
    norm_num at hl
  have hEinv : ‖E⁻¹‖ ≤ 2 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2) hb.1
    norm_num only [one_div,inv_div,inv_one,div_one] at h
    simpa only [norm_inv] using h
  have hEinv2 : ‖E⁻¹‖^2 ≤ 4 := by nlinarith [norm_nonneg E⁻¹]
  have hEplus : ‖E+1‖ ≤ 5/2 := by
    have h := norm_add_le E (1:ℂ)
    norm_num at h
    linarith [hb.2]
  have he := critical_exp_factor_error w hw
  have hex := Complex.norm_exp_sub_one_le (show ‖w‖ ≤ 1 by linarith)
  have hnum : ‖Complex.exp w-E^2‖ ≤ 10*‖w‖ := by
    rw [show Complex.exp w-E^2 = (Complex.exp w-1)-(E-1)*(E+1) by ring]
    calc
      _ ≤ ‖Complex.exp w-1‖+‖(E-1)*(E+1)‖ := norm_sub_le _ _
      _ ≤ 2*‖w‖+(3*‖w‖)*(5/2) := by
        rw [norm_mul]
        exact add_le_add hex (mul_le_mul he hEplus (norm_nonneg _) (by positivity))
      _ ≤ _ := by nlinarith [norm_nonneg w]
  have hfac : 1-Complex.exp w = -w*E := by
    have h := critical_exp_factor_identity w
    change w*E = _ at h
    linear_combination h
  have hid : w^2*(Complex.exp w/(1-Complex.exp w)^2-1/w^2) =
      (Complex.exp w-E^2)/E^2 := by
    rw [hfac]
    field_simp [hne,hE] <;> ring
  rw [hid]
  calc
    _ = ‖Complex.exp w-E^2‖*‖E⁻¹‖^2 := by
      simp only [div_eq_mul_inv,norm_mul,norm_pow,←inv_pow]
    _ ≤ (10*‖w‖)*4 := mul_le_mul hnum hEinv2 (sq_nonneg _) (by positivity)
    _ = _ := by ring

theorem critical_counterterm_weighted (w : ℂ) (hne : w ≠ 0) (hw : ‖w‖ ≤ 1/8) :
    ‖w‖*sqrt ‖w‖*‖Complex.exp w/(1-Complex.exp w)^2-1/w^2‖ ≤ 40 := by
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hne
  have h := critical_counterterm_cleared w hne hw
  rw [norm_mul,norm_pow] at h
  have hi : ‖w‖*‖Complex.exp w/(1-Complex.exp w)^2-1/w^2‖ ≤ 40 := by
    apply (mul_le_mul_left hr).mp
    convert h using 1 <;> ring
  have hs : sqrt ‖w‖ ≤ 1 := sqrt_le_one.mpr (by linarith)
  calc
    _ = sqrt ‖w‖*(‖w‖*‖Complex.exp w/(1-Complex.exp w)^2-1/w^2‖) := by ring
    _ ≤ sqrt ‖w‖*40 := mul_le_mul_of_nonneg_left hi (sqrt_nonneg _)
    _ ≤ 40 := mul_le_of_le_one_left (by norm_num) hs

/-- Actual local inverse geometry gives the Bessel comparison potential.
The inverse equation and small radial/tortoise domain are primitive inputs;
the O(abs(w)^(-3/2)) error is a proved output. No horizon unit-disk or
Re(rho)>=0 assumption is used, so exterior critical approaches are allowed. -/
theorem critical_rw_tortoise_remainder (L : ℝ) (ρ w : ℂ)
    (hρne : ρ ≠ 0) (hwne : w ≠ 0) (hρ : ‖ρ‖ ≤ 1/8) (hw : ‖w‖ ≤ 1/8)
    (hinv : criticalSourceZ ρ = Complex.exp w) :
    ‖w‖*sqrt ‖w‖*‖complexRWPotential L ρ-3/(4*w^2)‖ ≤
      4*(|L+3|+|L|+123)+30 := by
  have hc := critical_rw_weighted_bound L ρ hρne hρ
  rw [hinv] at hc
  have hcmp := critical_exp_norm_comparison w hw
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hwne
  have hdn : 1-Complex.exp w ≠ 0 := by
    intro he
    rw [he,norm_zero] at hcmp
    linarith [hcmp.1]
  have hd : ‖w‖ ≤ 2*‖1-Complex.exp w‖ := by linarith [hcmp.1]
  have hs : sqrt ‖w‖ ≤ 2*sqrt ‖1-Complex.exp w‖ := by
    apply sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [sq_sqrt (norm_nonneg (1-Complex.exp w))]
  have hweight : ‖w‖*sqrt ‖w‖ ≤ 4*(‖1-Complex.exp w‖*sqrt ‖1-Complex.exp w‖) := by
    calc
      _ ≤ (2*‖1-Complex.exp w‖)*(2*sqrt ‖1-Complex.exp w‖) :=
        mul_le_mul hd hs (sqrt_nonneg _) (by positivity)
      _ = _ := by ring
  have hc2 : ‖w‖*sqrt ‖w‖*‖criticalRWRemainder L ρ‖ ≤ 4*(|L+3|+|L|+123) := by
    have hm := mul_le_mul_of_nonneg_right hweight (norm_nonneg (criticalRWRemainder L ρ))
    nlinarith
  have hcounter := critical_counterterm_weighted w hwne hw
  have heq : complexRWPotential L ρ-3/(4*w^2) = criticalRWRemainder L ρ+
      (3/4:ℂ)*(Complex.exp w/(1-Complex.exp w)^2-1/w^2) := by
    unfold criticalRWRemainder
    rw [hinv]
    field_simp [hwne,hdn] <;> ring
  rw [heq]
  calc
    _ ≤ ‖w‖*sqrt ‖w‖*(‖criticalRWRemainder L ρ‖+
        ‖(3/4:ℂ)‖*‖Complex.exp w/(1-Complex.exp w)^2-1/w^2‖) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ‖criticalRWRemainder L ρ‖+
            ‖(3/4:ℂ)*(Complex.exp w/(1-Complex.exp w)^2-1/w^2)‖ := norm_add_le _ _
        _ = _ := by rw [norm_mul]
    _ = ‖w‖*sqrt ‖w‖*‖criticalRWRemainder L ρ‖+
        (3/4)*(‖w‖*sqrt ‖w‖*‖Complex.exp w/(1-Complex.exp w)^2-1/w^2‖) := by
      norm_num
      ring
    _ ≤ _ := by linarith

/-- Scaling to the actual comparison coordinate z=nu*w gives a
nu^(-1/2) perturbation. This is a local potential theorem, not a Jost
connection or a spectral matching theorem. -/
theorem critical_rw_scaled_remainder (L : ℝ) (ρ w ν : ℂ)
    (hρne : ρ ≠ 0) (hwne : w ≠ 0) (hνne : ν ≠ 0)
    (hρ : ‖ρ‖ ≤ 1/8) (hw : ‖w‖ ≤ 1/8)
    (hinv : criticalSourceZ ρ = Complex.exp w) :
    sqrt ‖ν‖*‖ν*w‖*sqrt ‖ν*w‖*
      ‖complexRWPotential L ρ/ν^2-3/(4*(ν*w)^2)‖ ≤
        4*(|L+3|+|L|+123)+30 := by
  have hn : ‖ν‖ ≠ 0 := norm_ne_zero_iff.mpr hνne
  have hid : complexRWPotential L ρ/ν^2-3/(4*(ν*w)^2) =
      (complexRWPotential L ρ-3/(4*w^2))/ν^2 := by
    field_simp [hνne,hwne] <;> ring
  rw [hid,norm_div,norm_pow,norm_mul,sqrt_mul (norm_nonneg ν)]
  have hs : (sqrt ‖ν‖)^2 = ‖ν‖ := sq_sqrt (norm_nonneg ν)
  have heq (a e : ℝ) : sqrt ‖ν‖*(‖ν‖*a)*(sqrt ‖ν‖*sqrt a)*
      (e/‖ν‖^2) = a*sqrt a*e := by
    field_simp [hn]
    linear_combination ‖ν‖*a*sqrt a*e*hs
  rw [heq]
  exact critical_rw_tortoise_remainder L ρ w hρne hwne hρ hw hinv

end RWZ
