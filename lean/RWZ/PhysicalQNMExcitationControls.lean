import RWZ.PhysicalQNMExcitation
import RWZ.PhysicalQNMExcitationSeedControls

namespace RWZ.PhysicalQNMExcitation.Controls
open Set Filter Metric MeasureTheory GreenKernel PhysicalQNM PhysicalQNMZeros
open scoped Topology ComplexConjugate

theorem actual_ell2_ready : ∃ N0 : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, N0 ≤ n → ExcitationFacts 2 (by decide) n 1 2 C :=
  actual_qnm_excitation_ready 2 (by decide) (by norm_num) (by norm_num)

theorem actual_ell2_index_rates :
    ∃ N0 : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, N0 ≤ n →
      ‖excitation 2 (by decide) (sPole 2 (by decide) n)-centerLeading n‖ ≤ C/((n:ℝ)*Real.sqrt (n:ℝ)) ∧
      ‖Complex.exp (sPole 2 (by decide) n*((1+2:ℝ):ℂ))*residueValue 2 (by decide) n 1 2+centerLeading n‖ ≤
        C/((n:ℝ)*Real.sqrt (n:ℝ)) :=
  actual_index_excitation_rates 2 (by decide) (by norm_num) (by norm_num)

theorem leading_excitation_model_known : (2*Complex.I)/(2*(-1:ℂ)*(4*Complex.I)) = -1/4 := by
  field_simp [Complex.I_ne_zero]
  ring_nf

theorem leading_Green_model_known : (2*Complex.I)/(-2*(-1:ℂ)*(4*Complex.I)) = 1/4 := by
  field_simp [Complex.I_ne_zero]
  ring_nf

theorem wrong_Green_sign_rejected : (1/4:ℂ) ≠ -1/4 := by norm_num
theorem wrong_missing_two_rejected : (-1/2:ℂ) ≠ -1/4 := by norm_num

theorem clockwise_single_pole_known :
    (-Complex.I)*Complex.exp (-Complex.I*(Complex.I*(-1:ℂ))*(0:ℝ))*(-Complex.I*(1:ℂ)*1*1) = -1 := by
  simp [←mul_assoc]

/-- A nonzero individual leading term can cancel with its partner. An
upper error bound therefore supplies no universal paired lower bound. -/
theorem pure_imaginary_pair_can_cancel : Complex.I ≠ 0 ∧ Complex.I+conj Complex.I = 0 := by simp

end RWZ.PhysicalQNMExcitation.Controls
