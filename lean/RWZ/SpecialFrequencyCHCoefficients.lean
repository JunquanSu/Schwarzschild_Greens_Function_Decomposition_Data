import RWZ.SpecialFrequencySelection

namespace RWZ
open PowerSeries Finset
set_option maxHeartbeats 1000000

noncomputable def chShiftCoeff (w : ℕ → ℂ) (N m : ℕ) : ℂ :=
  coeff ℂ m (X^N*physicalFrobeniusSeries w ((N:ℂ)/2))

noncomputable def chDelta (L : ℝ) (N : ℕ) : ℂ :=
  selectionCoeff (physicalRWCoeff L) N N-physicalTaylorCoeff (miracleSeed L) N

noncomputable def chSelected (L : ℝ) (N : ℕ) : ℂ :=
  (N:ℂ)*((L+1:ℝ):ℂ)^2*(-1)^N*chDelta L N

theorem ch_shift_coeff (w : ℕ → ℂ) (N m : ℕ) :
    chShiftCoeff w N m =
      if N ≤ m then physicalFrobeniusCoeff w ((N:ℂ)/2) (m-N) else 0 := by
  rw [chShiftCoeff, coeff_X_pow_mul']
  split_ifs <;> simp [physicalFrobeniusSeries]

theorem ch_shift_recurrence (w : ℕ → ℂ) (N : ℕ) (hw0 : w 0 = 0)
    (hN : 0 < N) (m : ℕ) (hm : 0 < m) :
    (m:ℂ)*((m:ℂ)-(N:ℂ))*chShiftCoeff w N m =
      ∑ j ∈ Ico 1 m, w (m-j)*chShiftCoeff w N j := by
  let B := X^N*physicalFrobeniusSeries w ((N:ℂ)/2)
  have h0 : coeff ℂ 0 B = 0 := by simp [B, coeff_X_pow_mul', not_le.mpr hN]
  have hc : coeff ℂ m (mk w*B) = ∑ j ∈ Ico 1 m, w (m-j)*coeff ℂ j B := by
    rw [mul_comm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_mk]
    rw [sum_range_succ]
    simp only [Nat.sub_self,hw0,mul_zero,add_zero]
    rw [←sum_range_add_sum_Ico _ (show 1 ≤ m from hm)]
    simp only [sum_range_one,Nat.sub_zero,h0,zero_mul,zero_add]
    apply sum_congr rfl
    intro j hj
    ring
  have he : physicalFrobeniusOperator w (-(N:ℂ)/2) B = 0 := by
    change physicalFrobeniusOperator w (-(N:ℂ)/2)
      (X^N*physicalFrobeniusSeries w ((N:ℂ)/2)) = 0
    rw [physical_frobenius_reflection_operator,
      physical_frobenius_formal_solution w _ hw0
        (fun j hj => physical_reflected_positive_regular N j hN hj), mul_zero]
  have h := congrArg (coeff ℂ m) he
  rw [physicalFrobeniusOperator,map_sub,map_add,coeff_C_mul,
    physical_euler_coeff,physical_euler_coeff,hc,map_zero] at h
  change (m:ℂ)*((m:ℂ)-(N:ℂ))*coeff ℂ m B = ∑ j ∈ Ico 1 m, w (m-j)*coeff ℂ j B
  linear_combination h

theorem ch_candidate_recurrence {L : ℝ} (hL : 6 ≤ L) (N : ℕ) (hN : 0 < N)
    (hfreq : (N:ℝ) = 2*darbouxGamma L) (m : ℕ) (hm : 0 < m) :
    (m:ℂ)*((m:ℂ)-(N:ℂ))*(physicalTaylorCoeff (miracleSeed L) m+
      chDelta L N*chShiftCoeff (physicalRWCoeff L) N m) =
      physicalRWCoeff L m+∑ j ∈ Ico 1 m, physicalRWCoeff L (m-j)*
        (physicalTaylorCoeff (miracleSeed L) j+chDelta L N*chShiftCoeff (physicalRWCoeff L) N j) := by
  rw [mul_add, miracle_seed_recurrence hL N hfreq m hm]
  have hr := ch_shift_recurrence (physicalRWCoeff L) N (physical_rw_coeff_zero L) hN m hm
  have he : (m:ℂ)*((m:ℂ)-(N:ℂ))*(chDelta L N*chShiftCoeff (physicalRWCoeff L) N m) =
      chDelta L N*∑ j ∈ Ico 1 m, physicalRWCoeff L (m-j)*chShiftCoeff (physicalRWCoeff L) N j := by
    rw [←hr]
    ring
  have hsum : (∑ j ∈ Ico 1 m, physicalRWCoeff L (m-j)*
      (physicalTaylorCoeff (miracleSeed L) j+chDelta L N*chShiftCoeff (physicalRWCoeff L) N j)) =
      (∑ j ∈ Ico 1 m, physicalRWCoeff L (m-j)*physicalTaylorCoeff (miracleSeed L) j)+
        chDelta L N*∑ j ∈ Ico 1 m, physicalRWCoeff L (m-j)*chShiftCoeff (physicalRWCoeff L) N j := by
    rw [Finset.mul_sum]
    simp_rw [mul_add, sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro j hj
    ring
  rw [he,hsum]
  ring

/-- Actual selected Taylor sequence equals the exact seed plus its uniquely
determined resonant multiple of the reflected POSITIVE canonical sequence. -/
theorem ch_selected_coefficients {L : ℝ} (hL : 6 ≤ L) (N : ℕ) (hN : 0 < N)
    (hfreq : (N:ℝ) = 2*darbouxGamma L) (m : ℕ) :
    selectionCoeff (physicalRWCoeff L) N m = physicalTaylorCoeff (miracleSeed L) m+
      chDelta L N*chShiftCoeff (physicalRWCoeff L) N m := by
  have hz := (miracle_actual_rw_obstruction_zero hL N hN hfreq).1
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hlt : m < N
    · rw [ch_shift_coeff, if_neg (not_le.mpr hlt), mul_zero, add_zero,
        selection_prefix_value _ N m hlt (physical_rw_coeff_zero L) hN hz,
        miracle_actual_rw_prefix hL N hfreq m hlt]
    · by_cases heq : m = N
      · subst m
        simp [ch_shift_coeff, physical_frobenius_unit, chDelta]
      · have hm : 0 < m := by omega
        have hd : (m:ℂ)*((m:ℂ)-(N:ℂ)) ≠ 0 :=
          mul_ne_zero (by exact_mod_cast hm.ne') (sub_ne_zero.mpr (by exact_mod_cast heq))
        apply mul_left_cancel₀ hd
        have hs := (eq_div_iff hd).mp (selection_coeff_step (physicalRWCoeff L) N
          (physical_rw_coeff_zero L) hN hz m hm heq)
        rw [mul_comm] at hs
        rw [hs,ch_candidate_recurrence hL N hN hfreq m hm]
        congr 1
        apply sum_congr rfl
        intro j hj
        rw [ih j (mem_Ico.mp hj).2]

end RWZ
