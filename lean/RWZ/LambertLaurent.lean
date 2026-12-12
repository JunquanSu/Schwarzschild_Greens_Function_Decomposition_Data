import RWZ.LambertQuadratic

namespace RWZ
open Real Complex Set Metric Filter
open scoped Topology

/-- Exact cancellation of the order-four pole, reduced to the constructed
quadratic factor. All error estimates in the application below are proved
from the actual rational potentials. -/
theorem lambert_laurent_cancellation {ρ z u α : ℂ} {C : ℝ}
    (hρ : ‖ρ‖ ≤ 1/8) (hC : 0 ≤ C)
    (hinv : (1-ρ)*Complex.exp ρ = z) (hu : ‖u-4*α‖ ≤ C*‖ρ‖) :
    ‖u-α*z/(lambertQuadratic ρ)^2‖ ≤ (C+164*‖α‖)*‖ρ‖ := by
  let g := lambertQuadratic ρ
  have hb := lambert_quadratic_bounds ρ hρ
  have hg : g ≠ 0 := by
    intro he
    have hz : ‖g‖ = 0 := by rw [he,norm_zero]
    have hb1 : 1/4 ≤ ‖g‖ := hb.1
    linarith [hb1]
  have hge : ‖g-(1/2:ℂ)‖ ≤ 2*‖ρ‖ := lambert_quadratic_error ρ (by linarith)
  have hgp : ‖g+(1/2:ℂ)‖ ≤ 5/4 := by
    have h := norm_add_le g (1/2:ℂ)
    norm_num at h
    linarith [hb.2]
  have hgi : ‖g⁻¹‖ ≤ 4 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/4) hb.1
    norm_num only [one_div,inv_div,inv_one,div_one] at h
    simpa only [norm_inv] using h
  have heq : ρ^2*g = 1-z := by
    have h := lambert_quadratic_identity ρ
    rwa [hinv] at h
  have he : u-α*z/g^2 = (u-4*α)+4*α*((g-(1/2:ℂ))*(g+(1/2:ℂ)))/g^2+α*ρ^2/g := by
    have hz : z = 1-ρ^2*g := by calc
      _ = 1-(1-z) := by ring
      _ = _ := by rw [heq]
    rw [hz]
    field_simp [hg]
    <;> ring
  have hprod : ‖g-(1/2:ℂ)‖*‖g+(1/2:ℂ)‖ ≤ (2*‖ρ‖)*(5/4) :=
    mul_le_mul hge hgp (norm_nonneg _) (by positivity)
  have hsq : ‖g⁻¹‖^2 ≤ 16 := by nlinarith [norm_nonneg g⁻¹]
  have h2 : ‖4*α*((g-(1/2:ℂ))*(g+(1/2:ℂ)))/g^2‖ ≤ 160*‖α‖*‖ρ‖ := by
    calc
      _ = 4*‖α‖*(‖g-(1/2:ℂ)‖*‖g+(1/2:ℂ)‖)*‖g⁻¹‖^2 := by
        simp only [div_eq_mul_inv,norm_mul,norm_pow,←inv_pow]
        norm_num
      _ ≤ 4*‖α‖*((2*‖ρ‖)*(5/4))*16 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hprod (by positivity)) hsq (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hrsmall : ‖ρ‖^2 ≤ ‖ρ‖ := by nlinarith [norm_nonneg ρ]
  have h3 : ‖α*ρ^2/g‖ ≤ 4*‖α‖*‖ρ‖ := by
    calc
      _ = (‖α‖*‖ρ‖^2)*‖g⁻¹‖ := by simp only [div_eq_mul_inv,norm_mul,norm_pow]
      _ ≤ (‖α‖*‖ρ‖)*4 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hrsmall (norm_nonneg _)) hgi (norm_nonneg _) (by positivity)
      _ = _ := by ring
  change ‖u-α*z/g^2‖ ≤ _
  rw [he]
  calc
    _ ≤ (‖u-4*α‖+‖4*α*((g-(1/2:ℂ))*(g+(1/2:ℂ)))/g^2‖)+‖α*ρ^2/g‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (C*‖ρ‖+160*‖α‖*‖ρ‖)+4*‖α‖*‖ρ‖ := add_le_add (add_le_add hu h2) h3
    _ = _ := by ring

theorem rw_cleared_deviation (L : ℝ) (ρ : ℂ) (hρ : ‖ρ‖ ≤ 1) :
    ‖(ρ-1)*((L:ℂ)*ρ-3)-3‖ ≤ (|L+3|+|L|)*‖ρ‖ := by
  have he : (ρ-1)*((L:ℂ)*ρ-3)-3 = -((L+3:ℝ):ℂ)*ρ+(L:ℂ)*ρ^2 := by push_cast; ring
  have hs : ‖ρ‖^2 ≤ ‖ρ‖ := by nlinarith [norm_nonneg ρ]
  rw [he]
  calc
    _ ≤ ‖-((L+3:ℝ):ℂ)*ρ‖+‖(L:ℂ)*ρ^2‖ := norm_add_le _ _
    _ = |L+3| * ‖ρ‖+|L| * ‖ρ‖^2 := by
      simp only [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,norm_pow]
    _ ≤ |L+3| * ‖ρ‖+|L| * ‖ρ‖ := add_le_add_left (mul_le_mul_of_nonneg_left hs (abs_nonneg L)) _
    _ = _ := by ring

noncomputable def closedRWRemainder (L : ℝ) (z : ℂ) : ℂ :=
  closedComplexRW L z-(3/4:ℂ)*z/(1-z)^2

theorem closed_rw_cleared_bound (L : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1)
    (hρ : ‖closedComplexRho z‖ ≤ 1/8) :
    ‖(closedComplexRho z)^4*closedRWRemainder L z‖ ≤
      (|L+3|+|L|+123)*‖closedComplexRho z‖ := by
  let ρ := closedComplexRho z
  let g := lambertQuadratic ρ
  have hρn : ρ ≠ 0 := closed_complex_rho_ne_zero z hz hz1
  have hgb := (lambert_quadratic_bounds ρ hρ).1
  have hgn : g ≠ 0 := by
    intro he
    change 1/4 ≤ ‖g‖ at hgb
    rw [he,norm_zero] at hgb
    norm_num at hgb
  have hq : 1-z = ρ^2*g := by
    have h := lambert_quadratic_identity ρ
    rw [closed_complex_rho_inverse z hz] at h
    exact h.symm
  have hid : ρ^4*closedRWRemainder L z =
      (ρ-1)*((L:ℂ)*ρ-3)-(3/4:ℂ)*z/g^2 := by
    unfold closedRWRemainder closedComplexRW complexRWPotential
    change ρ^4*((ρ-1)*((L:ℂ)*ρ-3)/ρ^4-(3/4:ℂ)*z/(1-z)^2) = _
    rw [hq]
    field_simp [hρn,hgn]
    <;> ring
  have hu : ‖(ρ-1)*((L:ℂ)*ρ-3)-4*(3/4:ℂ)‖ ≤ (|L+3|+|L|)*‖ρ‖ := by
    norm_num only
    exact rw_cleared_deviation L ρ (by linarith)
  have hc := lambert_laurent_cancellation hρ (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (closed_complex_rho_inverse z hz) hu
  change ‖ρ^4*closedRWRemainder L z‖ ≤ _
  rw [hid]
  norm_num at hc ⊢
  exact hc

theorem lambert_weighted_from_cleared {ρ z D : ℂ} {C : ℝ}
    (hρ : ρ ≠ 0) (hscale : ‖1-z‖ ≤ ‖ρ‖^2) (hD : ‖ρ^4*D‖ ≤ C*‖ρ‖) :
    ‖1-z‖*Real.sqrt ‖1-z‖*‖D‖ ≤ C := by
  have hr : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  have hs : Real.sqrt ‖1-z‖ ≤ ‖ρ‖ := Real.sqrt_le_iff.mpr ⟨hr.le,hscale⟩
  have hw : ‖1-z‖*Real.sqrt ‖1-z‖ ≤ ‖ρ‖^3 := by
    calc
      _ ≤ ‖ρ‖^2*‖ρ‖ := mul_le_mul hscale hs (Real.sqrt_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have hd : ‖ρ‖^3*‖D‖ ≤ C := by
    apply (mul_le_mul_right hr).mp
    calc
      _ = ‖ρ^4*D‖ := by rw [norm_mul,norm_pow]; ring
      _ ≤ _ := hD
  exact (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans hd

/-- Local physical RW weighted Laurent estimate with an explicit constant.
The principal 3/4 coefficient is cancelled from the actual source potential. -/
theorem closed_rw_weighted_local (L : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1)
    (hρ : ‖closedComplexRho z‖ ≤ 1/8) :
    ‖1-z‖*Real.sqrt ‖1-z‖*‖closedRWRemainder L z‖ ≤ |L+3|+|L|+123 := by
  have hs := (lambert_quadratic_norm_comparison _ _ hρ (closed_complex_rho_inverse z hz)).2
  apply lambert_weighted_from_cleared (closed_complex_rho_ne_zero z hz hz1)
    (show ‖1-z‖ ≤ ‖closedComplexRho z‖^2 by nlinarith [sq_nonneg ‖closedComplexRho z‖])
    (closed_rw_cleared_bound L z hz hz1 hρ)

private theorem cubic_norm_bound (a b c d : ℝ) (ρ : ℂ) (hρ : ‖ρ‖ ≤ 1) :
    ‖(a:ℂ)+(b:ℂ)*ρ+(c:ℂ)*ρ^2+(d:ℂ)*ρ^3‖ ≤ |a|+|b|+|c|+|d| := by
  have hp2 : ‖ρ‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hρ
  have hp3 : ‖ρ‖^3 ≤ 1 := pow_le_one₀ (norm_nonneg _) hρ
  calc
    _ ≤ ((‖(a:ℂ)‖+‖(b:ℂ)*ρ‖)+‖(c:ℂ)*ρ^2‖)+‖(d:ℂ)*ρ^3‖ :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ = ((|a|+|b| * ‖ρ‖)+|c| * ‖ρ‖^2)+|d| * ‖ρ‖^3 := by
      simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    _ ≤ _ := by
      linarith [mul_le_of_le_one_right (abs_nonneg b) hρ,
        mul_le_of_le_one_right (abs_nonneg c) hp2,
        mul_le_of_le_one_right (abs_nonneg d) hp3]

noncomputable def zerilliCleared (lam : ℝ) (ρ : ℂ) : ℂ :=
  (ρ-1)*(8*(lam:ℂ)^2*((lam:ℂ)+1)*ρ^3+12*(lam:ℂ)^2*ρ^2+18*(lam:ℂ)*ρ+9)/
    (2*(lam:ℂ)*ρ+3)^2

noncomputable def zerilliClearedConstant (lam : ℝ) : ℝ :=
  (|9-6*lam|+|18*lam-8*lam^2|+|4*lam^2*(1-2*lam)|+|8*lam^2*(lam+1)|)/9

/-- Actual polar rational numerator: its order-four coefficient is -1,
and the remainder has a proved linear rho bound on the physical half-plane. -/
theorem zerilli_cleared_deviation {lam : ℝ} (hlam : 0 < lam) (ρ : ℂ)
    (hre : 0 ≤ ρ.re) (hρ : ‖ρ‖ ≤ 1) :
    ‖zerilliCleared lam ρ+1‖ ≤ zerilliClearedConstant lam*‖ρ‖ := by
  let den := 2*(lam:ℂ)*ρ+3
  have hden : 3 ≤ ‖den‖ := by
    calc
      3 ≤ den.re := by dsimp [den]; norm_num; positivity
      _ ≤ _ := Complex.re_le_norm den
  have hdn : den ≠ 0 := by intro he; rw [he,norm_zero] at hden; norm_num at hden
  let P := ((9-6*lam:ℝ):ℂ)+((18*lam-8*lam^2:ℝ):ℂ)*ρ+
    ((4*lam^2*(1-2*lam):ℝ):ℂ)*ρ^2+((8*lam^2*(lam+1):ℝ):ℂ)*ρ^3
  let S := |9-6*lam|+|18*lam-8*lam^2|+|4*lam^2*(1-2*lam)|+|8*lam^2*(lam+1)|
  have hP : ‖P‖ ≤ S := cubic_norm_bound _ _ _ _ ρ hρ
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hid : zerilliCleared lam ρ+1 = ρ*P/den^2 := by
    unfold zerilliCleared
    change (ρ-1)*_/den^2+1 = _
    field_simp [hdn]
    dsimp [P,den]
    push_cast
    ring
  have hi : ‖den⁻¹‖ ≤ 1/3 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3) hden
    simpa only [one_div,norm_inv] using h
  have hi2 : ‖den⁻¹‖^2 ≤ 1/9 := by nlinarith [norm_nonneg den⁻¹]
  rw [hid]
  calc
    _ = ‖ρ‖*‖P‖*‖den⁻¹‖^2 := by simp only [div_eq_mul_inv,norm_mul,norm_pow,←inv_pow]
    _ ≤ ‖ρ‖*S*(1/9) := mul_le_mul (mul_le_mul_of_nonneg_left hP (norm_nonneg _)) hi2
      (sq_nonneg _) (mul_nonneg (norm_nonneg _) hS)
    _ = _ := by dsimp [zerilliClearedConstant,S]; ring

noncomputable def closedZerilliRemainder (lam : ℝ) (z : ℂ) : ℂ :=
  closedComplexZerilli lam z-(-1/4:ℂ)*z/(1-z)^2

theorem closed_zerilli_cleared_bound {lam : ℝ} (hlam : 0 < lam)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) (hρ : ‖closedComplexRho z‖ ≤ 1/8) :
    ‖(closedComplexRho z)^4*closedZerilliRemainder lam z‖ ≤
      (zerilliClearedConstant lam+41)*‖closedComplexRho z‖ := by
  let ρ := closedComplexRho z
  let g := lambertQuadratic ρ
  have hρn : ρ ≠ 0 := closed_complex_rho_ne_zero z hz hz1
  have hgb := (lambert_quadratic_bounds ρ hρ).1
  have hgn : g ≠ 0 := by
    intro he
    change 1/4 ≤ ‖g‖ at hgb
    rw [he,norm_zero] at hgb
    norm_num at hgb
  have hden : 2*(lam:ℂ)*ρ+3 ≠ 0 := closed_zerilli_pole_excluded hlam z hz hz1
  have hq : 1-z = ρ^2*g := by
    have h := lambert_quadratic_identity ρ
    rw [closed_complex_rho_inverse z hz] at h
    exact h.symm
  have hid : ρ^4*closedZerilliRemainder lam z = zerilliCleared lam ρ-(-1/4:ℂ)*z/g^2 := by
    unfold closedZerilliRemainder closedComplexZerilli complexZerilliPotential zerilliCleared
    change ρ^4*((ρ-1)*_/(ρ^4*(2*(lam:ℂ)*ρ+3)^2)-(-1/4:ℂ)*z/(1-z)^2) = _
    rw [hq]
    field_simp [hρn,hgn,hden]
    <;> ring
  have hu : ‖zerilliCleared lam ρ-4*(-1/4:ℂ)‖ ≤ zerilliClearedConstant lam*‖ρ‖ := by
    norm_num only
    simpa only [sub_neg_eq_add] using
      zerilli_cleared_deviation hlam ρ (closed_complex_rho_re_positive z hz hz1).le (by linarith)
  have hC : 0 ≤ zerilliClearedConstant lam := by unfold zerilliClearedConstant; positivity
  have hc := lambert_laurent_cancellation hρ hC (closed_complex_rho_inverse z hz) hu
  change ‖ρ^4*closedZerilliRemainder lam z‖ ≤ _
  rw [hid]
  norm_num at hc ⊢
  exact hc

theorem closed_zerilli_weighted_local {lam : ℝ} (hlam : 0 < lam)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) (hρ : ‖closedComplexRho z‖ ≤ 1/8) :
    ‖1-z‖*Real.sqrt ‖1-z‖*‖closedZerilliRemainder lam z‖ ≤ zerilliClearedConstant lam+41 := by
  have hs := (lambert_quadratic_norm_comparison _ _ hρ (closed_complex_rho_inverse z hz)).2
  apply lambert_weighted_from_cleared (closed_complex_rho_ne_zero z hz hz1)
    (show ‖1-z‖ ≤ ‖closedComplexRho z‖^2 by nlinarith [sq_nonneg ‖closedComplexRho z‖])
    (closed_zerilli_cleared_bound hlam z hz hz1 hρ)
end RWZ
