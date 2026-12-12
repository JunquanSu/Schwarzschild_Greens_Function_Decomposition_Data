import RWZ.GeneralASWalkEvaluationCH
import RWZ.GeneralASWalkEvaluationGeneral

namespace RWZ

theorem wae_control_walk_one_three :
    (chExactPoly Polynomial.X 3).eval 1=27 := by rw [wae_actual_walk_one]; norm_num

theorem wae_control_walk_two_three :
    (chExactPoly (Polynomial.X^2) 3).eval 1=78 := by
  rw [wae_actual_walk_two 3 (by norm_num)]
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem wae_control_general_m3_N2 :
    (chExactPoly (Polynomial.X^3) 2).eval 1=18 := by
  rw [wae_actual_walk_general 2 3 (by norm_num) (by norm_num)]
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem wae_control_actual_ell_two :
    ghcActualCH 2= -(310604:ℝ)/(3*Real.exp 8) ∧ 0<ghcActualW 2 :=
  ⟨ghc_actual_ch_ell_two,wae_actual_w_positive 2 (by norm_num)⟩

end RWZ
