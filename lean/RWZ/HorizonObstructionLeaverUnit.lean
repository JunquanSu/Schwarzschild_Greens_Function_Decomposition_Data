import RWZ.HorizonObstructionLeaverSeries

namespace RWZ.HorizonObstructionLeaver
open PowerSeries

/-- Coefficient/determinant relation with NO division or nonzero-alpha
premise. It remains valid at the resonant step itself. -/
theorem determinant_coeff_of_unit_solution (L : ℝ) (N : ℕ) (A : PowerSeries ℂ)
    (hA : coeff ℂ 0 A=1) (hE : seriesOperator L N A=0) :
    ∀ m : ℕ,(determinant N L m:ℂ)=(prefixProduct N m:ℂ)*coeff ℂ m A := by
  intro m
  induction m using Nat.twoStepInduction with
  | zero => simp [determinant,prefixProduct,hA]
  | one =>
    have h := congrArg (coeff ℂ 0) hE
    rw [operator_coeff_zero] at h
    simp only [map_zero,hA,mul_one] at h
    simp only [determinant,prefixProduct]
    push_cast at h ⊢
    linear_combination -h
  | more m ih0 ih1 =>
    rw [prefixProduct] at ih1
    push_cast at ih1
    have h := congrArg (coeff ℂ (m+1)) hE
    rw [operator_coeff_succ] at h
    simp only [map_zero] at h
    rw [determinant,prefixProduct,prefixProduct]
    push_cast at h ⊢
    rw [ih0,ih1]
    linear_combination -(prefixProduct N m:ℂ)*(alpha N m:ℂ)*h

/-- A formal unit solution at resonance N>=2 forces the AS factor to
vanish. This is a local formal boundary/ODE result; identification with
the actual Lambert Taylor obstruction remains separate. -/
theorem unit_solution_AS_condition (n : ℕ) (L : ℝ) (hL : 0≤L) (A : PowerSeries ℂ)
    (hA : coeff ℂ 0 A=1) (hE : seriesOperator L (n+2) A=0) :
    L^2-2*L-3*((n:ℝ)+2)=0 := by
  have h := determinant_coeff_of_unit_solution L (n+2) A hA hE (n+2)
  rw [prefixProduct_resonance (n+2) (by omega)] at h
  simp only [Complex.ofReal_zero,zero_mul] at h
  have hz : determinant (n+2) L (n+2)=0 := Complex.ofReal_eq_zero.mp h
  rw [determinant_AS_factorization] at hz
  have hp : 0<determinant (n+2) L n := top_determinant_positive hL (by omega)
  exact (mul_eq_zero.mp hz).resolve_right hp.ne'

theorem unit_solution_first_condition (L : ℝ) (A : PowerSeries ℂ)
    (hA : coeff ℂ 0 A=1) (hE : seriesOperator L 1 A=0) : L=3 := by
  have h := congrArg (coeff ℂ 0) hE
  rw [operator_coeff_zero] at h
  norm_num [alpha,diagonal,hA] at h
  have hr := congrArg Complex.re h
  norm_num at hr
  linarith

end RWZ.HorizonObstructionLeaver
