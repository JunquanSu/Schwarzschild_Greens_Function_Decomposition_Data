import RWZ.GeneralASWalkEvaluationMonomials

namespace RWZ
open PowerSeries Finset

theorem wae_actual_walk_derivative_coefficient (P : Polynomial ℚ) (N : ℕ) (hN : 0<N) :
    (chExactPoly P N).eval 1=( (N-1).factorial:ℚ)*
      coeff ℚ (N-1) (waeE N*derivative ℚ (waeEval P)) := by
  rw [wae_actual_walk_evaluation]
  have hs := wae_step_coefficient_certificate N 0 (N-1) (by omega) P
  rw [show N-1+1=N by omega] at hs
  change waeF N N P=_
  rw [hs]
  dsimp [waeF]
  rw [mul_assoc,wae_eval_step]
  simp

theorem wae_monomial_derivative (m : ℕ) (hm : 1≤m) :
    derivative ℚ (waeEval (Polynomial.X^m))=C ℚ (m:ℚ)*waeR^(m+1) := by
  rw [wae_eval_derivative]
  simp only [waeEval,Polynomial.derivative_X_pow,map_mul,Polynomial.aeval_C,
    map_pow,Polynomial.aeval_X,map_natCast]
  have he : waeR^2*waeR^(m-1)=waeR^(m+1) := by
    rw [←pow_add]
    congr 1
    omega
  calc
    _ = (m:PowerSeries ℚ)*(waeR^2*waeR^(m-1)) := by ring
    _ = _ := by rw [he]

theorem wae_r_power_coefficient (m k : ℕ) :
    coeff ℚ k (waeR^(m+1))=((m+k).choose m:ℚ) := by
  change coeff ℚ k ((PowerSeries.mk (1:ℕ→ℚ))^(m+1))=_
  rw [PowerSeries.mk_one_pow_eq_mk_choose_add]
  simp

/-- User's proposed all-N/all-m finite formula, now a theorem for the
actual frozen walk. The proof is the finite derivative certificate. -/
theorem wae_actual_walk_general (N m : ℕ) (hN : 1≤N) (hm : 1≤m) :
    (chExactPoly (Polynomial.X^m) N).eval 1=
      (m:ℚ)*((N-1).factorial:ℚ)*
        ∑ j ∈ range N, ((m+N-1-j).choose m:ℚ)*(N:ℚ)^j/(j.factorial:ℚ) := by
  rw [wae_actual_walk_derivative_coefficient _ N (by omega),wae_monomial_derivative m hm]
  have he : waeE N*(C ℚ (m:ℚ)*waeR^(m+1))=C ℚ (m:ℚ)*(waeE N*waeR^(m+1)) := by ring
  rw [he,coeff_C_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [show N-1+1=N by omega,wae_r_power_coefficient,waeE,coeff_mk]
  have hs : (∑ j ∈ range N, (N:ℚ)^j/(j.factorial:ℚ)*((m+(N-1-j)).choose m:ℚ))=
      ∑ j ∈ range N, ((m+N-1-j).choose m:ℚ)*(N:ℚ)^j/(j.factorial:ℚ) := by
    apply sum_congr rfl
    intro j hj
    rw [show m+(N-1-j)=m+N-1-j by have := mem_range.mp hj; omega]
    ring
  rw [show (N-1).succ=N by omega,hs]
  ring

end RWZ
