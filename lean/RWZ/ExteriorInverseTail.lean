import RWZ.ExteriorInverseFar

namespace RWZ
open Complex Set Metric Filter
open scoped Topology

theorem exterior_rw_radial_tail (L : ℝ) {ρ : ℂ} (hρ : 1 ≤ ‖ρ‖) :
    ‖complexRWPotential L ρ‖ ≤ 2*(|L|+3)/‖ρ‖^2 := by
  have hn : 0 < ‖ρ‖ := by linarith
  have h1 : ‖ρ-1‖ ≤ 2*‖ρ‖ := by
    have hh := norm_sub_le ρ (1:ℂ)
    norm_num only [norm_one] at hh
    linarith
  have h2 : ‖(L:ℂ)*ρ-3‖ ≤ (|L|+3)*‖ρ‖ := by
    have hh := norm_sub_le ((L:ℂ)*ρ) (3:ℂ)
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_ofNat] at hh
    nlinarith
  rw [complexRWPotential,norm_div,norm_mul,norm_pow]
  apply (div_le_iff₀ (pow_pos hn 4)).mpr
  calc
    _ ≤ (2*‖ρ‖)*((|L|+3)*‖ρ‖) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = _ := by field_simp; ring

theorem exterior_far_rw_tail (L : ℝ) (X : ℂ) (hX : X ∈ exteriorFarDomain) :
    ‖complexRWPotential L (exteriorFarRho X)‖ ≤ 8*(|L|+3)/‖X‖^2 := by
  have hb := (exterior_far_inverse X hX).2.2.2
  have hn : 0 < ‖exteriorFarRho X‖ := by linarith [hX.1]
  have hr : 0 < ‖X‖ := by linarith [hX.1]
  have hs : ‖X‖^2 ≤ 4*‖exteriorFarRho X‖^2 := by nlinarith
  apply (exterior_rw_radial_tail L (by linarith [hX.1])).trans
  apply (div_le_div_iff₀ (sq_pos_of_pos hn) (sq_pos_of_pos hr)).mpr
  have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*(|L|+3) by positivity)
  nlinarith

noncomputable def exteriorZTailCoefficient (lam : ℝ) : ℝ :=
  8*lam^2*(lam+1)+12*lam^2+18*lam+9

theorem exterior_z_radial_tail {lam : ℝ} (hlam : 1 ≤ lam) {ρ : ℂ} (hρ : 4 ≤ ‖ρ‖) :
    ‖complexZerilliPotential lam ρ‖ ≤ 2*exteriorZTailCoefficient lam/(lam^2*‖ρ‖^2) := by
  have hn : 0 < ‖ρ‖ := by linarith
  have hl : 0 < lam := by linarith
  have h1 : 1 ≤ ‖ρ‖ := by linarith
  have hn2 : ‖ρ‖^2 ≤ ‖ρ‖^3 := pow_le_pow_right₀ h1 (by omega)
  have hn1 : ‖ρ‖ ≤ ‖ρ‖^3 := by simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ 3 by omega)
  have hn0 : 1 ≤ ‖ρ‖^3 := one_le_pow₀ h1
  have hcut : ‖ρ-1‖ ≤ 2*‖ρ‖ := by
    have hh := norm_sub_le ρ (1:ℂ)
    norm_num only [norm_one] at hh
    linarith
  have hrev : 2*lam*‖ρ‖-3 ≤ ‖2*(lam:ℂ)*ρ+3‖ := by
    have hh := norm_sub_norm_le (2*(lam:ℂ)*ρ) (-3:ℂ)
    simpa [norm_mul,abs_of_pos hl,sub_neg_eq_add] using hh
  have hden : lam*‖ρ‖ ≤ ‖2*(lam:ℂ)*ρ+3‖ := by
    have hh := mul_le_mul_of_nonneg_right hlam hn.le
    linarith
  have hdpos : 0 < ‖2*(lam:ℂ)*ρ+3‖ := lt_of_lt_of_le (mul_pos hl hn) hden
  have hpoly : ‖8*(lam:ℂ)^2*((lam:ℂ)+1)*ρ^3+12*(lam:ℂ)^2*ρ^2+18*(lam:ℂ)*ρ+9‖ ≤
      exteriorZTailCoefficient lam*‖ρ‖^3 := by
    calc
      _ ≤ (‖8*(lam:ℂ)^2*((lam:ℂ)+1)*ρ^3+12*(lam:ℂ)^2*ρ^2‖+
          ‖18*(lam:ℂ)*ρ‖)+‖(9:ℂ)‖ :=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _ ≤ (‖8*(lam:ℂ)^2*((lam:ℂ)+1)*ρ^3‖+‖12*(lam:ℂ)^2*ρ^2‖+
          ‖18*(lam:ℂ)*ρ‖)+‖(9:ℂ)‖ := by gcongr; exact norm_add_le _ _
      _ = 8*lam^2*(lam+1)*‖ρ‖^3+12*lam^2*‖ρ‖^2+18*lam*‖ρ‖+9 := by
        simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,norm_ofNat,
          abs_of_pos hl]
        rw [show (lam:ℂ)+1 = ((lam+1:ℝ):ℂ) by push_cast; rfl]
        simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < lam+1)]
      _ ≤ _ := by
        dsimp [exteriorZTailCoefficient]
        nlinarith [mul_le_mul_of_nonneg_left hn2 (show 0 ≤ 12*lam^2 by positivity),
          mul_le_mul_of_nonneg_left hn1 (show 0 ≤ 18*lam by positivity)]
  rw [complexZerilliPotential,norm_div,norm_mul,norm_mul,norm_pow,norm_pow]
  apply (div_le_iff₀ (mul_pos (pow_pos hn 4) (sq_pos_of_pos hdpos))).mpr
  calc
    _ ≤ (2*‖ρ‖)*(exteriorZTailCoefficient lam*‖ρ‖^3) :=
      mul_le_mul hcut hpoly (norm_nonneg _) (by positivity)
    _ = (2*exteriorZTailCoefficient lam/(lam^2*‖ρ‖^2))*(‖ρ‖^4*(lam*‖ρ‖)^2) := by
      field_simp
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [exteriorZTailCoefficient]; positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hden 2) (by positivity)

theorem exterior_far_z_tail {lam : ℝ} (hlam : 1 ≤ lam) (X : ℂ) (hX : X ∈ exteriorFarDomain) :
    ‖complexZerilliPotential lam (exteriorFarRho X)‖ ≤
      8*exteriorZTailCoefficient lam/(lam^2*‖X‖^2) := by
  have hb := (exterior_far_inverse X hX).2.2.2
  have hn : 0 < ‖exteriorFarRho X‖ := by linarith [hX.1]
  have hr : 0 < ‖X‖ := by linarith [hX.1]
  have hl : 0 < lam := by linarith
  have hs : ‖X‖^2 ≤ 4*‖exteriorFarRho X‖^2 := by nlinarith
  apply (exterior_z_radial_tail hlam (by linarith [hX.1])).trans
  apply (div_le_div_iff₀ (mul_pos (sq_pos_of_pos hl) (sq_pos_of_pos hn))
    (mul_pos (sq_pos_of_pos hl) (sq_pos_of_pos hr))).mpr
  have hc : 0 ≤ 2*exteriorZTailCoefficient lam*lam^2 := by dsimp [exteriorZTailCoefficient]; positivity
  have hh := mul_le_mul_of_nonneg_left hs hc
  nlinarith

end RWZ
