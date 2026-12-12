import RWZ.GeneralASStokesResiduesOrigin
import RWZ.GeneralASStokesResiduesHorizon

namespace RWZ

theorem gsr_control_seed_ell_two : gsrOriginSeed 4 8= -1164765/524288 := by
  rw [gsr_origin_seed_explicit (by norm_num : (0:ℝ)<4) 8 (by omega) (by decide)]
  norm_num [gsrOriginSum,Finset.sum_range_succ,Nat.factorial]

theorem gsr_control_zero_ell_two : gsrResidueZero 2=(-1356677505225/274877906944:ℂ) := by
  rw [gsr_actual_zero_formula 2 (by omega)]
  norm_num [multipoleL,removableASIndex,gsr_control_seed_ell_two]

theorem gsr_control_one_ell_two :
    gsrResidueOne 2=((-94501215*Real.exp 8/274877906944:ℝ):ℂ) := by
  rw [gsr_actual_one_formula 2 (by omega)]
  norm_num [multipoleL,removableASIndex,gsr_scale_ell_two]
  ring

end RWZ
