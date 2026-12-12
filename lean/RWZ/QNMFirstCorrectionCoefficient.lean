import RWZ.QNMFirstCorrectionIntegral
import RWZ.PhysicalHorizon

namespace RWZ.QNMFirstCorrection
open Real Complex

/-- Integral form of the coefficient; identification with physical transfer
is a separate theorem, not hidden in this definition. -/
noncomputable def alpha (ell : ℕ) : ℝ := π*(1-multipoleL ell)*jOneIntegral/4

noncomputable def frequencyCoefficient (ell : ℕ) : ℝ :=
  sqrt 2*(multipoleL ell-1)*jOneIntegral/12

theorem alpha_negative (ell : ℕ) (hell : 2≤ell) : alpha ell<0 := by
  have hL := multipole_L_bound ell hell
  have hJ := jOne_integral_positive
  unfold alpha
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg pi_pos (by linarith)) hJ) (by norm_num)

theorem frequency_coefficient_positive (ell : ℕ) (hell : 2≤ell) :
    0<frequencyCoefficient ell := by
  have hL := multipole_L_bound ell hell
  have hJ := jOne_integral_positive
  have hLm : 0<multipoleL ell-1 := by linarith
  unfold frequencyCoefficient
  positivity

theorem coefficient_normalization (ell : ℕ) :
    3*π*frequencyCoefficient ell+sqrt 2*alpha ell=0 := by
  unfold frequencyCoefficient alpha
  ring

end RWZ.QNMFirstCorrection
