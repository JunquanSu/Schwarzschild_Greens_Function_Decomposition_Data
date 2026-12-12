import RWZ.PhysicalFrobeniusSource

namespace RWZ

/-- Exact unit input w_1=1; no floating-point or native decision oracle. -/
theorem physical_frobenius_factor_two_control :
    physicalFrobeniusResidue (fun _ => 1) 1 = (1/2:ℂ) := by
  norm_num [physicalFrobeniusResidue,horizonObstruction]

theorem physical_frobenius_wrong_residue_rejected :
    physicalFrobeniusResidue (fun _ => 1) 1 ≠ (1:ℂ) := by
  rw [physical_frobenius_factor_two_control]
  norm_num

theorem physical_frobenius_positive_nu_control :
    physicalFrobeniusCoeff (fun _ => 1) (1/2) 1 = (1/2:ℂ) := by
  norm_num [physical_frobenius_step]

theorem physical_frobenius_wrong_nu_rejected :
    physicalFrobeniusCoeff (fun _ => 1) (1/2) 1 ≠ (1/3:ℂ) := by
  rw [physical_frobenius_positive_nu_control]
  norm_num

theorem physical_frobenius_source_sign_control :
    physicalSourceResidue (fun _ => 1) 1 = (-1/2:ℂ) := by
  simp [physicalSourceResidue,physical_frobenius_factor_two_control]
  norm_num

end RWZ
