import RWZ.GeneralASHorizonComparisonWronskian
import RWZ.GeneralASHorizonComparisonBounds
import RWZ.SpecialFrequencyCHExact
import RWZ.SpecialFrequencySelectionControl

namespace RWZ
open PowerSeries

theorem ghc_control_selected_not_raw :
    selectionCoeff selectionControlSource 2 2= -(1:ℂ)/2 ∧
      physicalFrobeniusCoeff selectionControlSource (-1) 2=0 :=
  selection_control_finite_nonzero_raw_zero

theorem ghc_actual_ch_ell_two : ghcActualCH 2= -310604/(3*Real.exp 8) := by
  have h := ghc_actual_ch_real 2 (by norm_num)
  rw [ch_exact_integer_ell_two_ch] at h
  apply Complex.ofReal_injective
  rw [←h]
  push_cast
  ring

theorem ghc_co_ell_two : asOutgoingCO 2= -16777216/(135*Real.exp 8) := by
  rw [as_outgoing_co_explicit 2 (by norm_num)]
  norm_num [multipoleL,removableASIndex,Nat.factorial]
  ring

theorem ghc_actual_ell_two_comparison : asOutgoingCO 2<ghcActualCH 2 ∧ ghcActualCH 2<0 := by
  constructor
  · rw [ghc_actual_ch_ell_two,ghc_co_ell_two]
    have he := Real.exp_pos (8:ℝ)
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  · exact ghc_actual_ch_negative 2 (by norm_num)

theorem ghc_printed_ch_ell_two : ghcPrintedCH 2=ghcActualCH 2 := by
  rw [ghc_actual_ch_ell_two]
  norm_num [ghcPrintedCH,ghcExpSum,ghcExpTerm,multipoleL,removableASIndex,
    Finset.sum_range_succ,Nat.factorial]
  ring

/-- All-integer comparison of the printed candidate with actual CO. This
does NOT replace the missing general equality candidate=actual CH. -/
theorem ghc_co_lt_printed_ch (ell : ℕ) (hell : 2≤ell) :
    asOutgoingCO ell<ghcPrintedCH ell := by
  by_cases he : ell=2
  · subst ell
    rw [ghc_printed_ch_ell_two]
    exact ghc_actual_ell_two_comparison.1
  · exact ghc_co_lt_printed_ch_large ell (by omega)

theorem ghc_actual_ell_two_w_positive : 0<ghcActualW 2 := by
  have hc := ghc_actual_ell_two_comparison
  have ho := as_outgoing_co_negative 2 (by norm_num)
  dsimp [ghcActualW]
  norm_num [multipoleL,removableASIndex]
  apply div_pos_of_neg_of_neg
  · nlinarith
  · nlinarith

theorem ghc_control_square8 : coeff ℂ 8 (ghcSeedSeries 6*ghcSeedSeries 6)=
    (11093/21:ℂ)*chExactUnit^8 := by
  have h := ghc_actual_delta_square (L:=6) (by norm_num) 8 (by norm_num)
    (by norm_num [darbouxGamma])
  have hc := ch_exact_actual_ch_scaled
  rw [chSelected,h] at hc
  norm_num at hc
  linear_combination (-1/196:ℂ)*hc

theorem ghc_control_square_nonzero : coeff ℂ 8 (ghcSeedSeries 6*ghcSeedSeries 6)≠0 := by
  rw [ghc_control_square8]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ ch_exact_unit_ne_zero)

end RWZ
