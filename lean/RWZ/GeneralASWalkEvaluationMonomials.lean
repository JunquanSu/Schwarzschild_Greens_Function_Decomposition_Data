import RWZ.GeneralASWalkEvaluationCertificate

namespace RWZ
open Finset PowerSeries

theorem wae_actual_walk_one (N : ℕ) :
    (chExactPoly Polynomial.X N).eval 1=(N:ℚ)^N := by
  rw [wae_actual_walk_evaluation]
  have he : waeE N*(1-X)*waeEval Polynomial.X=waeE N := by
    dsimp [waeEval]
    rw [Polynomial.aeval_X]
    rw [mul_assoc,mul_comm (1-X) waeR,wae_r_inverse,mul_one]
  rw [he]
  simp only [waeE,coeff_mk]
  have hf : (N.factorial:ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero N
  field_simp

theorem wae_e_r_coefficient (N k : ℕ) :
    coeff ℚ k (waeE N*waeR)=∑ j ∈ range (k+1), (N:ℚ)^j/(j.factorial:ℚ) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [waeE,coeff_mk,wae_r_coeff,mul_one]

theorem wae_actual_walk_two_sum (N : ℕ) :
    (chExactPoly (Polynomial.X^2) N).eval 1=
      (N.factorial:ℚ)*∑ j ∈ range (N+1), (N:ℚ)^j/(j.factorial:ℚ) := by
  rw [wae_actual_walk_evaluation]
  have hr : (1-X)*waeR=1 := by rw [mul_comm]; exact wae_r_inverse
  have he : waeE N*(1-X)*waeEval (Polynomial.X^2)=waeE N*waeR := by
    dsimp [waeEval]
    simp only [map_pow,Polynomial.aeval_X]
    calc
      _ = waeE N*((1-X)*waeR)*waeR := by ring
      _ = _ := by rw [hr,mul_one]
  rw [he,wae_e_r_coefficient]

theorem wae_factorial_predecessor_term (N : ℕ) (hN : 1≤N) :
    (N.factorial:ℚ)*((N:ℚ)^(N-1)/((N-1).factorial:ℚ))=(N:ℚ)^N := by
  have he : N-1+1=N := by omega
  have hf := congrArg (fun k : ℕ => (k:ℚ)) (Nat.factorial_succ (N-1))
  rw [he] at hf
  push_cast at hf
  have hz : ((N-1).factorial:ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (N-1)
  rw [hf]
  field_simp
  have hp : (N:ℚ)*(N:ℚ)^(N-1)=(N:ℚ)^N := by rw [←pow_succ',he]
  linear_combination ((N-1).factorial:ℚ)*hp

/-- The second actual walk evaluation, with exactly j=0,...,N-2 in the
remaining finite sum. No extrapolation from low orders. -/
theorem wae_actual_walk_two (N : ℕ) (hN : 2≤N) :
    (chExactPoly (Polynomial.X^2) N).eval 1=
      2*(N:ℚ)^N+(N.factorial:ℚ)*
        ∑ j ∈ range (N-1), (N:ℚ)^j/(j.factorial:ℚ) := by
  rw [wae_actual_walk_two_sum]
  have hs : (∑ j ∈ range (N+1), (N:ℚ)^j/(j.factorial:ℚ))=
      (∑ j ∈ range (N-1), (N:ℚ)^j/(j.factorial:ℚ))+
        (N:ℚ)^(N-1)/((N-1).factorial:ℚ)+(N:ℚ)^N/(N.factorial:ℚ) := by
    have hn : N+1=(N-1)+1+1 := by omega
    rw [hn,sum_range_succ,sum_range_succ]
    simp only [show N-1+1=N by omega]
  rw [hs,mul_add,mul_add,wae_factorial_predecessor_term N (by omega)]
  have hf : (N.factorial:ℚ)≠0 := by exact_mod_cast Nat.factorial_ne_zero N
  field_simp
  <;> ring

theorem wae_walk_add (P Q : Polynomial ℚ) (N : ℕ) :
    chExactPoly (P+Q) N=chExactPoly P N+chExactPoly Q N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [chExactPoly,ih,chExactStep,Polynomial.derivative_add]
    ring

theorem wae_walk_const_mul (c : ℚ) (P : Polynomial ℚ) (N : ℕ) :
    chExactPoly (Polynomial.C c*P) N=Polynomial.C c*chExactPoly P N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [chExactPoly,ih,chExactStep,Polynomial.derivative_mul,
      Polynomial.derivative_C,zero_mul,zero_add]
    ring

theorem wae_walk_constant (c : ℚ) (N : ℕ) (hN : 0<N) :
    chExactPoly (Polynomial.C c) N=0 := by
  cases N with
  | zero => omega
  | succ N =>
    induction N with
    | zero => simp [chExactPoly,chExactStep]
    | succ N ih =>
      change chExactStep (N+1) (chExactPoly (Polynomial.C c) (N+1))=0
      rw [ih (by omega)]
      simp [chExactStep]

end RWZ
