import RWZ.SpecialFrequencyCHExactTables

namespace RWZ
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 2048

def chExactDValue : ℕ → ℚ
  | 0 => 0
  | 1 => 6/49
  | 2 => 31/98
  | 3 => 89/98
  | 4 => 275/98
  | 5 => 13861/1470
  | 6 => 26629/735
  | 7 => 318923/1680
  | _ => 0

theorem ch_exact_actual_prefix (m : ℕ) (hm : m < 8) :
    physicalFrobeniusCoeff (physicalRWCoeff 6) (-4) m =
      (chExactSeedValue m:ℂ)*chExactUnit^m := by
  have hp := miracle_actual_rw_prefix (by norm_num : (6:ℝ) ≤ 6) 8
    (by norm_num [darbouxGamma]) m hm
  norm_num at hp
  rw [←hp,ch_exact_actual_seed_table m (by omega)]

theorem ch_exact_dvalue_step (m : ℕ) (hm : 0 < m) (hm8 : m < 8) :
    chExactDValue m =
      ((∑ j ∈ Ico 1 m, chExactRWValue (m-j)*chExactDValue j)-
        2*(m:ℚ)*chExactSeedValue m)/((m:ℚ)*((m:ℚ)-8)) := by
  interval_cases m <;> norm_num [chExactDValue,chExactRWValue,chExactSeedValue,
    sum_Ico_eq_sum_range,sum_range_succ]

theorem ch_exact_actual_prefix_derivative (m : ℕ) : m < 8 →
    selectionPrefixDerivative (physicalRWCoeff 6) 8 m =
      (chExactDValue m:ℂ)*chExactUnit^m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm0 : m = 0
    · subst m
      rw [selection_prefix_derivative_zero]
      norm_num [chExactDValue]
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    have hs : (∑ j ∈ Ico 1 m, physicalRWCoeff 6 (m-j)*
        selectionPrefixDerivative (physicalRWCoeff 6) 8 j) =
        (∑ j ∈ Ico 1 m, (chExactRWValue (m-j):ℂ)*(chExactDValue j:ℂ))*chExactUnit^m := by
      rw [sum_mul]
      apply sum_congr rfl
      intro j hj
      have hjm := (mem_Ico.mp hj).2
      rw [ch_exact_actual_rw_table (m-j) ((Nat.sub_le m j).trans (by omega)),
        ih j hjm (lt_trans hjm hm)]
      have he : chExactUnit^(m-j)*chExactUnit^j = chExactUnit^m := by
        rw [←pow_add,Nat.sub_add_cancel (mem_Ico.mp hj).2.le]
      rw [←he]
      ring
    have hp := ch_exact_actual_prefix m hm
    have hc : (chExactDValue m:ℂ) =
        ((∑ j ∈ Ico 1 m, (chExactRWValue (m-j):ℂ)*(chExactDValue j:ℂ))-
          2*(m:ℂ)*(chExactSeedValue m:ℂ))/((m:ℂ)*((m:ℂ)-8)) := by
      exact_mod_cast ch_exact_dvalue_step m hmpos hm
    rw [selection_prefix_derivative_step (physicalRWCoeff 6) 8 m hmpos hm,hs]
    norm_num only [Nat.cast_ofNat]
    rw [hp,hc]
    ring

theorem ch_exact_selected_coefficient :
    selectionCoeff (physicalRWCoeff 6) 8 8 = (-42037/490:ℂ)*chExactUnit^8 := by
  have h := selection_ell_two_N8
  have hs : (∑ j ∈ Ico 1 8, physicalRWCoeff 6 (8-j)*selectionPrefixDerivative (physicalRWCoeff 6) 8 j) =
      (∑ j ∈ Ico 1 8, (chExactRWValue (8-j):ℂ)*(chExactDValue j:ℂ))*chExactUnit^8 := by
    rw [sum_mul]
    apply sum_congr rfl
    intro j hj
    rw [ch_exact_actual_rw_table (8-j) (by omega),ch_exact_actual_prefix_derivative j (mem_Ico.mp hj).2]
    have he : chExactUnit^(8-j)*chExactUnit^j = chExactUnit^8 := by
      rw [←pow_add,Nat.sub_add_cancel (mem_Ico.mp hj).2.le]
    rw [←he]
    ring
  rw [h,hs]
  norm_num [sum_Ico_eq_sum_range,sum_range_succ,chExactRWValue,chExactDValue]
  ring

theorem ch_exact_seed_eight :
    physicalTaylorCoeff (miracleSeed 6) 8 = (131072/735:ℂ)*chExactUnit^8 := by
  simpa [chExactSeedValue] using ch_exact_actual_seed_table 8 (by norm_num)

end RWZ
