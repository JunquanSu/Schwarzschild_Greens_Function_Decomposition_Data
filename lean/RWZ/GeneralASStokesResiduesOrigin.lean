import RWZ.GeneralASStokesResiduesDensity
import RWZ.GeneralASStokesResiduesScale

namespace RWZ
open Polynomial Finset

noncomputable def gsrOriginSum (N : ℕ) : ℝ := ∑ j ∈ range N, (N:ℝ)^j/(j.factorial:ℝ)
noncomputable def gsrOriginSeed (b : ℝ) (N : ℕ) : ℝ :=
  (N:ℝ)*b^2*(asHorizonFactor b N*(asOutgoingC b-1)*gsrOriginSum N+
    asOutgoingAlpha b (N:ℝ)-asOutgoingBeta b (N:ℝ))

theorem gsr_trunc_at_minus_one (N : ℕ) (hN : 0<N) :
    (asExpTrunc (N:ℝ) (N-1)).eval (-1)=gsrOriginSum N := by
  simp only [asExpTrunc,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X]
  rw [show N-1+1=N by omega]
  apply sum_congr rfl
  intro j hj
  dsimp [asExpCoefficient]
  rw [div_mul_eq_mul_div,←mul_pow]
  norm_num

theorem gsr_actual_origin_seed (ell : ℕ) (hell : 2≤ell) :
    (gsrNumerator ell).eval 0=gsrOriginSeed (multipoleL ell-2) (removableASIndex ell) := by
  have he := as_actual_index_even ell
  simp only [gsrNumerator,eval_mul,eval_C,eval_comp,eval_sub,eval_X,eval_one,zero_sub,
    asOutgoingK,eval_add,eval_pow,he.neg_one_pow,pow_succ,one_mul,one_pow,
    gsr_trunc_at_minus_one _ (removable_as_index_positive ell hell),gsrOriginSeed]
  ring

theorem gsr_origin_sum_positive (N : ℕ) (hN : 0<N) : 0<gsrOriginSum N := by
  apply sum_pos'
  · intro j hj
    positivity
  · refine ⟨0,mem_range.mpr hN,?_⟩
    norm_num

theorem gsr_alpha_minus_beta {b : ℝ} (hb : 0<b) (v : ℝ) (hv : 0<v) :
    asOutgoingAlpha b v-asOutgoingBeta b v<0 := by
  have hc : 1<asOutgoingC b := by
    rw [asOutgoingC,lt_div_iff₀ hb]
    linarith
  have hd : 0<asOutgoingDelta b := by dsimp [asOutgoingDelta]; positivity
  have he : asOutgoingAlpha b v-asOutgoingBeta b v=
      ((1-asOutgoingC b)/b^2-asOutgoingDelta b)/v := by
    dsimp [asOutgoingAlpha,asOutgoingBeta]
    field_simp
    <;> ring
  rw [he]
  have hq : (1-asOutgoingC b)/b^2<0 :=
    div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hb)
  exact div_neg_of_neg_of_pos (by linarith) hv

theorem gsr_origin_seed_negative {b : ℝ} (hb : 0<b) (N : ℕ) (hN : 2≤N) (he : Even N) :
    gsrOriginSeed b N<0 := by
  have hn : (0:ℝ)<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hc : 0<asOutgoingC b-1 := by
    have : 1<asOutgoingC b := by rw [asOutgoingC,lt_div_iff₀ hb]; linarith
    linarith
  have hd := as_horizon_factor_negative hb N hN he
  have hs := gsr_origin_sum_positive N (by omega)
  have ha := gsr_alpha_minus_beta hb (N:ℝ) hn
  rw [gsrOriginSeed]
  apply mul_neg_of_pos_of_neg (by positivity)
  have hh := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hd hc) hs
  linarith

theorem gsr_origin_seed_explicit {b : ℝ} (hb : 0<b) (N : ℕ) (hN : 2≤N) (he : Even N) :
    gsrOriginSeed b N=
      -(9*(N:ℝ)*((N-1).factorial:ℝ)/((N:ℝ)^N*b*(b+3)))*gsrOriginSum N-
        3*(2*b+3)/(b*(b+3)) := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast (show N≠0 by omega)
  have hb0 := hb.ne'
  have hb3 : b+3≠0 := by positivity
  rw [gsrOriginSeed,as_horizon_factor_explicit hb N hN he]
  dsimp [asOutgoingC,asOutgoingAlpha,asOutgoingBeta,asOutgoingDelta]
  field_simp
  <;> ring

theorem gsr_actual_zero_formula (ell : ℕ) (hell : 2≤ell) :
    gsrResidueZero ell=(-(gsrOriginSeed (multipoleL ell-2) (removableASIndex ell))^2:ℝ) := by
  have he := as_actual_index_even ell
  rw [gsrResidueZero,gsrZeroRegular]
  simp only [mul_zero,Complex.exp_zero,one_mul,zero_sub,pow_succ,he.neg_one_pow,one_mul]
  have hp : (gsrP ell).eval 0=(((gsrNumerator ell).eval 0:ℝ):ℂ) := by
    simp [gsrP,eval_map,Polynomial.coeff_zero_eq_eval_zero]
  rw [hp,gsr_actual_origin_seed ell hell]
  push_cast
  ring

theorem gsr_actual_zero_negative (ell : ℕ) (hell : 2≤ell) :
    (gsrResidueZero ell).re<0 := by
  rw [gsr_actual_zero_formula ell hell]
  simp only [Complex.ofReal_re]
  have hL := multipole_L_bound ell hell
  have hs := gsr_origin_seed_negative (b:=multipoleL ell-2) (by linarith)
    (removableASIndex ell) (as_actual_index_ge_two ell hell) (as_actual_index_even ell)
  nlinarith [sq_pos_of_neg hs]

end RWZ
