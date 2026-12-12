import RWZ.GeneralASStokesResiduesTaylor
import RWZ.GeneralASStokesResiduesScale

namespace RWZ

theorem gsr_actual_one_formula (ell : ℕ) (hell : 2≤ell) :
    gsrResidueOne ell=
      ((Real.exp (removableASIndex ell:ℝ)*gsrOneScale (multipoleL ell-2) (removableASIndex ell):ℝ):ℂ) := by
  rw [gsr_actual_one_coefficient,gsr_actual_k_series,
    gsr_finite_coefficient _ _ _ _ _ (as_actual_index_ge_two ell hell) (as_actual_index_even ell),
    gsr_alpha_cancellation _ _ (as_actual_index_ge_two ell hell) (as_actual_index_even ell)]
  have he : Complex.exp (removableASIndex ell:ℂ)=
      ((Real.exp (removableASIndex ell:ℝ):ℝ):ℂ) := by simp
  rw [he,gsrOneScale]
  push_cast
  ring

theorem gsr_scale_ell_two : gsrOneScale 4 8= -94501215/274877906944 := by
  rw [gsr_scale_factorization (by norm_num : (0:ℝ)<4) 8 (by omega) (by decide)]
  norm_num [ghcExpSum,ghcExpTerm,Finset.sum_range_succ,Nat.factorial]

theorem gsr_actual_scale_negative (ell : ℕ) (hell : 2≤ell) :
    gsrOneScale (multipoleL ell-2) (removableASIndex ell)<0 := by
  by_cases he : ell=2
  · subst ell
    norm_num [multipoleL,removableASIndex,gsr_scale_ell_two]
  · have hell3 : 3≤ell := by omega
    have hL : 12≤multipoleL ell := by
      have hh : (3:ℝ)≤(ell:ℝ) := by exact_mod_cast hell3
      dsimp [multipoleL]
      nlinarith
    apply gsr_scale_negative_large (by linarith : 10≤multipoleL ell-2) _
      (as_actual_index_ge_two ell hell) (as_actual_index_even ell)
    have hi := as_actual_index_relation ell
    nlinarith

theorem gsr_actual_one_negative (ell : ℕ) (hell : 2≤ell) :
    (gsrResidueOne ell).re<0 := by
  rw [gsr_actual_one_formula ell hell]
  simp only [Complex.ofReal_re]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (gsr_actual_scale_negative ell hell)

end RWZ
