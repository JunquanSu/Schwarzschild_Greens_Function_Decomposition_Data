import RWZ.QNMFirstCorrectionHorizonCritical
import RWZ.QNMFirstCorrectionUPMatrix

namespace RWZ.QNMFirstCorrection
open Real Complex

theorem first_operator_bound (F : BesselFramePerturbationState →L[ℂ] BesselFramePerturbationState)
    {R : ℝ} (hR : 1≤R) :
    ‖ContinuousLinearMap.id ℂ BesselFramePerturbationState+(1/(sqrt R:ℂ)) • F‖≤1+‖F‖ := by
  have hs : 1≤sqrt R := by simpa using sqrt_le_sqrt hR
  have hp : 0<sqrt R := zero_lt_one.trans_le hs
  have hn : ‖(1/(sqrt R:ℂ))‖≤1 := by
    simp only [norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg R)]
    exact (div_le_one hp).mpr hs
  have hsm := (norm_smul_le (1/(sqrt R:ℂ)) F).trans
    ((mul_le_mul_of_nonneg_right hn (norm_nonneg F)).trans_eq (one_mul _))
  exact (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hsm)

end RWZ.QNMFirstCorrection
