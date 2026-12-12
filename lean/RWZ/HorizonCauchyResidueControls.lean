import RWZ.HorizonCauchyResidue
import RWZ.PhysicalFrobeniusControl

namespace RWZ
open Real

/-- A new exact N=2 model control tests the axial slope and 2N denominator. -/
theorem horizon_residue_rw_model_two :
    physicalSourceResidue (fun j : ℕ => (3/4:ℂ)*(j:ℂ)) 2 = (15/64:ℂ) := by
  have hb : physicalFrobeniusCoeff (fun j : ℕ => (3/4:ℂ)*(j:ℂ)) (-1) 1 = (-3/4:ℂ) := by
    rw [physical_frobenius_step]
    norm_num
  unfold physicalSourceResidue physicalFrobeniusResidue horizonObstruction
  rw [show Finset.Ico (1:ℕ) 2 = {1} by decide, Finset.sum_singleton]
  rw [show -((2:ℕ):ℂ)/2 = (-1:ℂ) by norm_num, hb]
  norm_num

/-- The polar model has the opposite sign, with the same normalization. -/
theorem horizon_residue_zerilli_model_two :
    physicalSourceResidue (fun j : ℕ => (-1/4:ℂ)*(j:ℂ)) 2 = (-9/64:ℂ) := by
  have hb : physicalFrobeniusCoeff (fun j : ℕ => (-1/4:ℂ)*(j:ℂ)) (-1) 1 = (1/4:ℂ) := by
    rw [physical_frobenius_step]
    norm_num
  unfold physicalSourceResidue physicalFrobeniusResidue horizonObstruction
  rw [show Finset.Ico (1:ℕ) 2 = {1} by decide, Finset.sum_singleton]
  rw [show -((2:ℕ):ℂ)/2 = (-1:ℂ) by norm_num, hb]
  norm_num

/-- Wrong polar sign is rejected at an exact, nonasymptotic finite control. -/
theorem horizon_residue_wrong_polar_sign_rejected :
    physicalSourceResidue (fun j : ℕ => (-1/4:ℂ)*(j:ℂ)) 2 ≠ (9/64:ℂ) := by
  rw [horizon_residue_zerilli_model_two]
  norm_num

/-- Removing the derivative factor two would double the finite obstruction. -/
theorem horizon_residue_wrong_denominator_rejected :
    physicalSourceResidue (fun j : ℕ => (3/4:ℂ)*(j:ℂ)) 2 ≠ (15/32:ℂ) := by
  rw [horizon_residue_rw_model_two]
  norm_num

-- These are existing proved interfaces, not new assumptions or duplicate proofs.
#check physical_frobenius_resonant_prefix
#check physical_source_residue_formula
#check physical_source_residue_limit
#check physical_frobenius_factor_two_control
#check physical_frobenius_source_sign_control

#print axioms horizon_physical_rw_signed_residue_bound
#print axioms horizon_physical_zerilli_signed_residue_bound
#print axioms horizon_physical_fixed_ell_signed_bounds
#print axioms horizon_residue_rw_model_two
#print axioms horizon_residue_zerilli_model_two

end RWZ
