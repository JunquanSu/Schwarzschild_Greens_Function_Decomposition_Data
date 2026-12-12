import RWZ.ExteriorCriticalTailHeight

namespace RWZ
open Real Complex

noncomputable def exteriorCriticalTailRadialConstant (L b : ℝ) : ℝ :=
  |L|+(|L|+3)/b+3/b^2

theorem exterior_critical_tail_radial_constant_pos (L : ℝ) {b : ℝ} (hb : 0 < b) :
    0 < exteriorCriticalTailRadialConstant L b := by
  unfold exteriorCriticalTailRadialConstant
  positivity

theorem exterior_critical_tail_radial_bound (L : ℝ) {ρ : ℂ} {b : ℝ}
    (hb : 0 < b) (hbr : b ≤ ‖ρ‖) :
    ‖complexRWPotential L ρ‖ ≤ exteriorCriticalTailRadialConstant L b/‖ρ‖^2 := by
  let r := ‖ρ‖
  have hr : 0 < r := lt_of_lt_of_le hb hbr
  have hnum : ‖(ρ-1)*((L:ℂ)*ρ-3)‖ ≤ (r+1)*(|L| * r+3) := by
    rw [norm_mul]
    apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
    · simpa only [norm_one] using norm_sub_le ρ 1
    · have hn := norm_sub_le ((L:ℂ)*ρ) 3
      simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat] using hn
  have hraw : ‖complexRWPotential L ρ‖ ≤ (r+1)*(|L| * r+3)/r^4 := by
    unfold complexRWPotential
    rw [norm_div,norm_pow]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hquad : ‖complexRWPotential L ρ‖*r^2 ≤ (r+1)*(|L| * r+3)/r^2 :=
    (mul_le_mul_of_nonneg_right hraw (sq_nonneg r)).trans_eq (by field_simp; ring)
  have he : (r+1)*(|L| * r+3)/r^2 = |L|+(|L|+3)*(1/r)+3*(1/r^2) := by
    field_simp
    ring
  rw [he] at hquad
  have hi : 1/r ≤ 1/b := one_div_le_one_div_of_le hb hbr
  have hs : 1/r^2 ≤ 1/b^2 := one_div_le_one_div_of_le (sq_pos_of_pos hb)
    (by nlinarith only [hb,hbr])
  have hconst : |L|+(|L|+3)*(1/r)+3*(1/r^2) ≤ exteriorCriticalTailRadialConstant L b := by
    unfold exteriorCriticalTailRadialConstant
    have h1 := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ |L|+3)
    have h2 := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 3)
    calc
      _ ≤ |L|+(|L|+3)*(1/b)+3*(1/b^2) := by nlinarith only [h1,h2]
      _ = _ := by ring
  exact (le_div_iff₀ (sq_pos_of_pos hr)).mpr (hquad.trans hconst)

end RWZ
