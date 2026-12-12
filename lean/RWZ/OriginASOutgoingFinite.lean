import RWZ.OriginASOutgoing

namespace RWZ
open Polynomial Finset

/-- Literal finite sum, including every coefficient and normalization. -/
noncomputable def originASOutgoingFiniteValue (b : ℝ) (N : ℕ) : ℝ :=
  -(3*((N-1).factorial:ℝ)*(∑ j ∈ range N, (N:ℝ)^j/(j.factorial:ℝ))/(N:ℝ)^N+
    (2*b+3)/(N:ℝ))/(b^2*(b+3))

theorem origin_as_outgoing_k_zero_formula {b : ℝ} (hb : 0 < b) (N : ℕ)
    (hN : 2 ≤ N) (heven : Even N) :
    (asOutgoingK b N).eval (-1) = (3/b)*originASOutgoingFiniteValue b N := by
  have hb0 := hb.ne'
  have hb3 : b+3 ≠ 0 := by positivity
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N≠0 by omega)
  have hp : (-1:ℝ)^N = 1 := by simpa using heven.neg_pow (1:ℝ)
  have hp1 : (-1:ℝ)^(N+1) = -1 := by rw [pow_succ,hp]; ring
  have he : (asOutgoingK b N).eval (-1) =
      asHorizonFactor b N*(-1+asOutgoingC b)*(asExpTrunc (N:ℝ) (N-1)).eval (-1)+
        (asOutgoingAlpha b (N:ℝ)-asOutgoingBeta b (N:ℝ)) := by
    simp only [asOutgoingK,eval_add,eval_mul,eval_C,eval_pow,eval_X,hp,hp1,mul_one,mul_neg_one]
    ring
  rw [he,as_horizon_factor_explicit hb N hN heven,
    origin_as_outgoing_trunc_neg_one,origin_as_outgoing_alpha_beta hb (by positivity : 0<(N:ℝ))]
  have hpred : N-1+1=N := by omega
  rw [hpred]
  dsimp [asOutgoingC,originASOutgoingFiniteValue]
  field_simp
  ring

/-- Actual primitive value, rather than a fitted or limiting constant. -/
theorem origin_as_actual_omega_zero_formula (ell : ℕ) (hell : 2 ≤ ell) :
    asOmega (multipoleL ell) (removableASIndex ell) 0 =
      originASOutgoingFiniteValue (multipoleL ell-2) (removableASIndex ell) := by
  have hL := multipole_L_bound ell hell
  have hb : 0 < multipoleL ell-2 := by linarith
  have hp : (0:ℝ) ≠ asPole (multipoleL ell) := by
    have := as_pole_negative hL
    linarith
  rw [as_omega_k_formula hL _ (as_actual_index_ge_two ell hell)
    (as_actual_index_relation ell) 0 hp]
  simp only [mul_zero,Real.exp_zero,one_mul,zero_sub]
  rw [origin_as_outgoing_k_zero_formula hb _ (as_actual_index_ge_two ell hell) (as_actual_index_even ell)]
  dsimp [asPole]
  field_simp

theorem origin_as_outgoing_ell_two_exact :
    asOmega (multipoleL 2) (removableASIndex 2) 0 = -388255/16777216 := by
  rw [origin_as_actual_omega_zero_formula 2 (by omega)]
  norm_num [originASOutgoingFiniteValue,multipoleL,removableASIndex,
    Finset.sum_range_succ,Nat.factorial_succ]

end RWZ
