import RWZ.ExteriorCriticalReturnSource

namespace RWZ
open Real Complex Set
open scoped Topology

noncomputable def exteriorCriticalReturnConstant (ell : ℕ) : ℝ :=
  Real.pi^2*(2*(|multipoleL ell|+3)+
    64*exteriorCriticalTailRadialConstant (multipoleL ell) (1/8))

theorem exterior_critical_return_constant_eq (ell : ℕ) :
    exteriorCriticalReturnConstant ell = (578*|multipoleL ell|+13830)*Real.pi^2 := by
  unfold exteriorCriticalReturnConstant exteriorCriticalTailRadialConstant
  ring

theorem exterior_critical_return_constant_positive (ell : ℕ) :
    0 < exteriorCriticalReturnConstant ell := by
  rw [exterior_critical_return_constant_eq]
  positivity

/-- Exact rational RW estimate, with no desired critical asymptotic input. -/
theorem exterior_critical_return_small_rw (L : ℝ) {ρ : ℂ} (hρ : ρ ≠ 0)
    (hsmall : ‖ρ‖ ≤ 1/8) :
    ‖complexRWPotential L ρ‖*‖ρ‖^4 ≤ 2*(|L|+3) := by
  have hr : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  have hnum : ‖(ρ-1)*((L:ℂ)*ρ-3)‖ ≤ (‖ρ‖+1)*(|L| * ‖ρ‖+3) := by
    rw [norm_mul]
    apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
    · simpa only [norm_one] using norm_sub_le ρ 1
    · simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
        using norm_sub_le ((L:ℂ)*ρ) 3
  have h1 : ‖ρ‖+1 ≤ 2 := by linarith
  have h2 : |L| * ‖ρ‖+3 ≤ |L|+3 := by
    have ht := mul_le_mul_of_nonneg_left (by linarith : ‖ρ‖ ≤ 1) (abs_nonneg L)
    linarith
  have he : ‖complexRWPotential L ρ‖*‖ρ‖^4 = ‖(ρ-1)*((L:ℂ)*ρ-3)‖ := by
    unfold complexRWPotential
    rw [norm_div,norm_pow]
    field_simp
  rw [he]
  exact hnum.trans (mul_le_mul h1 h2 (by positivity) (by norm_num))

/-- Uniform actual principal-exterior RW bound on the ENTIRE lower leg.
There is no upper restriction on h and no assumed imaginary-axis extension. -/
theorem exterior_critical_return_actual_weighted (ell : ℕ) {h y : ℝ}
    (hh : 0 < h) (hy : 0 ≤ y) (hyπ : y < Real.pi) :
    ‖exteriorPotential .axial ell (exteriorCriticalTailPoint h y)‖*(Real.pi-y)^2 ≤
      exteriorCriticalReturnConstant ell := by
  let X := exteriorCriticalTailPoint h y
  let ρ := exteriorComplexRho X
  let L := multipoleL ell
  have hX : 0 < X.re := by simpa only [X,exterior_critical_tail_point_re] using hh
  have hρ : ρ ≠ 0 := exterior_slit_rho_ne_zero (exterior_complex_inverse X hX).1
  have hr : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  have hQ : exteriorPotential .axial ell X = complexRWPotential L ρ := by
    simp only [exteriorPotential,exteriorRadialQ,exterior_analytic_rho_right X hX,ρ,L]
  change ‖exteriorPotential .axial ell X‖*(Real.pi-y)^2 ≤ _
  rw [hQ]
  by_cases hs : ‖ρ‖ ≤ 1/8
  · have hd := exterior_critical_return_small_radial hh hy hyπ.le hs
    have hd2 : (Real.pi-y)^2 ≤ Real.pi^2*‖ρ‖^4 := by
      have hp : 0 ≤ Real.pi-y := by linarith
      have ht := mul_self_le_mul_self hp hd
      nlinarith only [ht]
    have hraw := exterior_critical_return_small_rw L hρ hs
    calc
      _ ≤ ‖complexRWPotential L ρ‖*(Real.pi^2*‖ρ‖^4) :=
        mul_le_mul_of_nonneg_left hd2 (norm_nonneg _)
      _ = Real.pi^2*(‖complexRWPotential L ρ‖*‖ρ‖^4) := by ring
      _ ≤ Real.pi^2*(2*(|L|+3)) := mul_le_mul_of_nonneg_left hraw (sq_nonneg _)
      _ ≤ exteriorCriticalReturnConstant ell := by
        unfold exteriorCriticalReturnConstant
        dsimp [L]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        have hp := exterior_critical_tail_radial_constant_pos (multipoleL ell) (by norm_num : (0:ℝ)<1/8)
        linarith
  · have hbr : (1/8:ℝ) ≤ ‖ρ‖ := (not_le.mp hs).le
    let C := exteriorCriticalTailRadialConstant L (1/8)
    have hC : 0 < C := exterior_critical_tail_radial_constant_pos L (by norm_num)
    have hb := exterior_critical_tail_radial_bound L (by norm_num : (0:ℝ)<1/8) hbr
    have hp : ‖complexRWPotential L ρ‖*‖ρ‖^2 ≤ C :=
      (le_div_iff₀ (sq_pos_of_pos hr)).mp hb
    have hrs : (1/64:ℝ) ≤ ‖ρ‖^2 := by nlinarith only [hbr]
    have hn := mul_le_mul_of_nonneg_left hrs (norm_nonneg (complexRWPotential L ρ))
    have hq : ‖complexRWPotential L ρ‖ ≤ 64*C := by linarith
    have hd : (Real.pi-y)^2 ≤ Real.pi^2 := by nlinarith only [hy,hyπ,Real.pi_pos]
    calc
      _ ≤ (64*C)*Real.pi^2 := mul_le_mul hq hd (sq_nonneg _) (by positivity)
      _ ≤ exteriorCriticalReturnConstant ell := by
        unfold exteriorCriticalReturnConstant
        dsimp [C,L]
        have h1 : 0 ≤ 2*(|multipoleL ell|+3) := by positivity
        nlinarith [mul_nonneg (sq_nonneg Real.pi) h1]

theorem exterior_critical_return_actual_bound (ell : ℕ) {h y : ℝ}
    (hh : 0 < h) (hy : 0 ≤ y) (hyπ : y < Real.pi) :
    ‖exteriorPotential .axial ell (exteriorCriticalTailPoint h y)‖ ≤
      exteriorCriticalReturnConstant ell/(Real.pi-y)^2 :=
  (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hyπ))).mpr
    (exterior_critical_return_actual_weighted ell hh hy hyπ)

end RWZ
