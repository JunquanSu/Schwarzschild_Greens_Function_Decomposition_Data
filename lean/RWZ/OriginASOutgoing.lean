import RWZ.GeneralASOutgoing

namespace RWZ
open Real Complex Set Filter Metric Polynomial Finset
open scoped Topology

/-- Exact origin evaluation of the SAME finite exponential polynomial
used by the actual selected AS outgoing solution. -/
theorem origin_as_outgoing_trunc_neg_one (v : ℝ) (n : ℕ) :
    (asExpTrunc v n).eval (-1) = ∑ j ∈ range (n+1), v^j/(j.factorial:ℝ) := by
  simp only [asExpTrunc,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X]
  apply Finset.sum_congr rfl
  intro j _
  unfold asExpCoefficient
  rw [div_mul_eq_mul_div,←mul_pow]
  congr 1
  ring

theorem origin_as_outgoing_trunc_positive {v : ℝ} (hv : 0 < v) (n : ℕ) :
    0 < (asExpTrunc v n).eval (-1) := by
  rw [origin_as_outgoing_trunc_neg_one]
  apply Finset.sum_pos
  · intro j _
    exact div_pos (pow_pos hv _) (by exact_mod_cast Nat.factorial_pos j)
  · exact Finset.nonempty_range_iff.mpr (by omega)

theorem origin_as_outgoing_alpha_beta {b v : ℝ} (hb : 0 < b) (hv : 0 < v) :
    asOutgoingAlpha b v-asOutgoingBeta b v = -3*(2*b+3)/(v*b^3*(b+3)) := by
  have hb0 := hb.ne'
  have hv0 := hv.ne'
  have hb3 : b+3 ≠ 0 := by positivity
  dsimp [asOutgoingAlpha,asOutgoingBeta,asOutgoingC,asOutgoingDelta]
  field_simp
  ring

theorem origin_as_outgoing_k_origin_negative {b : ℝ} (hb : 0 < b) (N : ℕ)
    (hN : 2 ≤ N) (heven : Even N) : (asOutgoingK b N).eval (-1) < 0 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hd := as_horizon_factor_negative hb N hN heven
  have hE := origin_as_outgoing_trunc_positive hn (N-1)
  have hc : 0 < -1+asOutgoingC b := by
    have he : -1+asOutgoingC b = 3/b := by unfold asOutgoingC; field_simp
    rw [he]
    exact div_pos (by norm_num) hb
  have hpow : (-1:ℝ)^N = 1 := by simpa using heven.neg_pow (1:ℝ)
  have hpow1 : (-1:ℝ)^(N+1) = -1 := by rw [pow_succ,hpow]; ring
  have he : (asOutgoingK b N).eval (-1) =
      asHorizonFactor b N*(-1+asOutgoingC b)*(asExpTrunc (N:ℝ) (N-1)).eval (-1)+
        (asOutgoingAlpha b (N:ℝ)-asOutgoingBeta b (N:ℝ)) := by
    simp only [asOutgoingK,eval_add,eval_mul,eval_C,eval_pow,eval_X,hpow,hpow1,mul_one,mul_neg_one]
    ring
  rw [he,origin_as_outgoing_alpha_beta hb hn]
  have hfirst : asHorizonFactor b N*(-1+asOutgoingC b)*(asExpTrunc (N:ℝ) (N-1)).eval (-1) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hd hc) hE
  have hsecond : -3*(2*b+3)/((N:ℝ)*b^3*(b+3)) < 0 :=
    div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  linarith

/-- Actual fixed-integer physical AS finite primitive at rho=0 is
strictly negative. No nonzero/sign/outgoing matching premise is supplied. -/
theorem origin_as_actual_omega_zero_negative (ell : ℕ) (hell : 2 ≤ ell) :
    asOmega (multipoleL ell) (removableASIndex ell) 0 < 0 := by
  have hL := multipole_L_bound ell hell
  have hb : 0 < multipoleL ell-2 := by linarith
  have hN := as_actual_index_ge_two ell hell
  have hfreq := as_actual_index_relation ell
  have hp : (0:ℝ) ≠ asPole (multipoleL ell) := by
    have h := as_pole_negative hL
    linarith
  rw [as_omega_k_formula hL (removableASIndex ell) hN hfreq 0 hp]
  simp only [mul_zero,Real.exp_zero,one_mul,zero_sub]
  apply div_neg_of_neg_of_pos
  · exact origin_as_outgoing_k_origin_negative hb (removableASIndex ell) hN (as_actual_index_even ell)
  · exact neg_pos.mpr (as_pole_negative hL)

theorem origin_as_actual_omega_zero_nonzero (ell : ℕ) (hell : 2 ≤ ell) :
    asOmega (multipoleL ell) (removableASIndex ell) 0 ≠ 0 :=
  (origin_as_actual_omega_zero_negative ell hell).ne

end RWZ
