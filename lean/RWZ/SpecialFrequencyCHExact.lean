import RWZ.SpecialFrequencyCHExactPrefix

namespace RWZ

theorem ch_exact_actual_ch_scaled :
    chSelected 6 8 = (-310604/3:ℂ)*chExactUnit^8 := by
  rw [chSelected,chDelta,ch_exact_selected_coefficient,ch_exact_seed_eight]
  norm_num
  ring

theorem ch_exact_unit_eight : chExactUnit^8 = (Real.exp 8:ℂ)⁻¹ := by
  rw [chExactUnit,←Complex.exp_nat_mul]
  norm_num
  simp only [Complex.exp_neg,Complex.ofReal_exp]

/-- Exact evaluated ACTUAL ell2 CH constant. No table, decimal, CAS output
or desired coefficient is a hypothesis of this theorem. -/
theorem ch_exact_actual_ch :
    chSelected 6 8 = -(310604:ℂ)/(3*(Real.exp 8:ℂ)) := by
  rw [ch_exact_actual_ch_scaled,ch_exact_unit_eight]
  ring

theorem ch_exact_integer_ell_two_ch :
    chSelected (multipoleL 2) (removableASIndex 2) = -(310604:ℂ)/(3*(Real.exp 8:ℂ)) := by
  convert ch_exact_actual_ch using 1 <;> norm_num [multipoleL,removableASIndex]

theorem ch_exact_actual_ch_nonzero : chSelected 6 8 ≠ 0 := by
  rw [ch_exact_actual_ch]
  exact div_ne_zero (by norm_num) (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)))

theorem ch_exact_actual_selected_not_raw :
    selectionCoeff (physicalRWCoeff 6) 8 8 ≠ physicalFrobeniusCoeff (physicalRWCoeff 6) (-4) 8 := by
  have hr := selection_resonant_raw_assigned (physicalRWCoeff 6) 8 (by norm_num)
  norm_num at hr
  rw [hr,ch_exact_selected_coefficient]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ ch_exact_unit_ne_zero)

theorem ch_exact_actual_ell_two_field (X : ℝ) :
    chFiniteField 6 8 X = chPhi 6 X*(1-(310604:ℂ)/(3*(Real.exp 8:ℂ))*(chIntegral 6 X:ℂ)) := by
  rw [ch_actual_selection (by norm_num : (6:ℝ) ≤ 6) 8 (by norm_num)
    (by norm_num [darbouxGamma]),ch_exact_actual_ch]
  ring

end RWZ
