import RWZ.GreenKernelHorizonSplitModes
import RWZ.GreenKernelHorizonSplitControls

namespace RWZ.GreenKernel.HorizonSplit.ModeControls
open Set Filter MeasureTheory
open scoped Topology

theorem first_frequency : piaFrequency 0 = Complex.I*(1/2:ℂ) := by
  simp [piaFrequency]

theorem actual_first_term (X Y T : ℝ) :
    piaTerm .axial 2 (by decide) 0 X Y T = horizonPhysicalMode .axial 2 1 X Y 1 T :=
  pia_term_eq_canonical .axial 2 (by decide) 0 X Y T

theorem RW_N8_coefficient_zero : horizonModeCoefficient .axial 2 8 = 0 := by
  change physicalSourceResidue (physicalRWCoeff (multipoleL 2)) 8 = 0
  rw [show multipoleL 2 = 6 by norm_num [multipoleL]]
  exact miracle_ell_two_N8.2

/-- The actual N8 residue/time term vanishes. This is not a statement about
a raw assigned split point or the finite algebraically-special kernel. -/
theorem actual_RW_N8_zero (X Y T : ℝ) :
    piaResidue .axial 2 (by decide) 7 X Y = 0 ∧ piaTerm .axial 2 (by decide) 7 X Y T = 0 := by
  constructor
  · rw [pia_residue_eq_neg_product]
    simp [horizonModeResidueProduct,RW_N8_coefficient_zero]
  · rw [pia_term_eq_canonical]
    simp [horizonPhysicalMode,horizonModeResidueProduct,RW_N8_coefficient_zero]

theorem wrong_upper_exponent_rejected :
    Complex.exp (-Complex.I*piaFrequency 0*(2:ℂ)) ≠ (Real.exp (-1):ℂ) := by
  have he := pia_exponential 0 (2:ℝ)
  norm_num at he
  have he' : Complex.exp (-Complex.I*piaFrequency 0*(2:ℂ)) = Complex.exp (1:ℂ) := by
    simpa only [neg_mul] using he
  rw [he',show Complex.exp (1:ℂ) = (Real.exp 1:ℂ) from (Complex.ofReal_exp 1).symm]
  intro h
  have hr := Real.exp_injective (Complex.ofReal_inj.mp h)
  norm_num at hr

/-- At T=0 the +i upper orientation applied to the actual reflected
residue is nonzero at a concrete physical N1 witness; -i is rejected. -/
theorem wrong_upper_orientation_rejected :
    ∃ X : ℝ, piaTerm .axial 2 (by decide) 0 X X 0 ≠
      (-Complex.I)*Complex.exp (-Complex.I*piaFrequency 0*(0:ℂ))*
        piaResidue .axial 2 (by decide) 0 X X := by
  obtain ⟨X,hR⟩ := Controls.first_residue_nonzero_somewhere
  have hr := (pia_residue_limit .axial 2 (by decide) 0 X X).limUnder_eq
  change piaResidue .axial 2 (by decide) 0 X X =
    -Complex.I*horizonDirectResidue (horizonUpperModesExpansion .axial 2 (by decide)) 1 X X at hr
  refine ⟨X,fun he => ?_⟩
  unfold piaTerm at he
  rw [hr] at he
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one] at he
  apply hR
  have hi : Complex.I*(-Complex.I) = 1 := by simp
  have hm : (-Complex.I)*(-Complex.I) = -1 := by simp
  simp only [←mul_assoc,hi,hm,one_mul,neg_one_mul] at he
  linear_combination (1/2:ℂ)*he

end RWZ.GreenKernel.HorizonSplit.ModeControls

#print axioms RWZ.GreenKernel.HorizonSplit.ModeControls.actual_RW_N8_zero
#print axioms RWZ.GreenKernel.HorizonSplit.ModeControls.wrong_upper_exponent_rejected
#print axioms RWZ.GreenKernel.HorizonSplit.ModeControls.wrong_upper_orientation_rejected
