import RWZ.GeneralASWalkEvaluationSeries

namespace RWZ
open PowerSeries

noncomputable def waeF (N k : ℕ) (P : Polynomial ℚ) : ℚ :=
  (k.factorial:ℚ)*coeff ℚ k (waeE N*(1-X)*waeEval P)

/-- Finite coefficient integration by parts. The exponent N is fixed and
the actual walk index n is tied to the remaining coefficient order. -/
theorem wae_step_series_certificate (N n k : ℕ) (hN : N=n+k+1) (P : Polynomial ℚ) :
    waeE N*(1-X)*waeEval (chExactStep n P)=
      derivative ℚ (waeE N*waeEval P)-C ℚ (k+1:ℚ)*(waeE N*waeEval P) := by
  rw [mul_assoc,wae_eval_step,Derivation.leibniz,wae_e_derivative]
  subst N
  simp only [smul_eq_mul,map_natCast,map_add,map_one,Nat.cast_add,Nat.cast_one]
  ring

theorem wae_step_coefficient_certificate (N n k : ℕ) (hN : N=n+k+1) (P : Polynomial ℚ) :
    waeF N (k+1) P=waeF N k (chExactStep n P) := by
  have hc := congrArg (coeff ℚ k) (wae_step_series_certificate N n k hN P)
  rw [map_sub,coeff_derivative,coeff_C_mul] at hc
  have he : waeE N*(1-X)*waeEval P=(1-X)*(waeE N*waeEval P) := by ring
  dsimp [waeF]
  rw [hc,he,sub_mul,one_mul,map_sub,coeff_succ_X_mul,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem wae_walk_invariant (P : Polynomial ℚ) (N n : ℕ) (hn : n≤N) :
    waeF N (N-n) (chExactPoly P n)=waeF N N P := by
  induction n with
  | zero => simp [chExactPoly]
  | succ n ih =>
    have hn' : n≤N := by omega
    have hk : N=n+(N-(n+1))+1 := by omega
    have hs := wae_step_coefficient_certificate N n (N-(n+1)) hk (chExactPoly P n)
    rw [show N-(n+1)+1=N-n by omega] at hs
    rw [chExactPoly,←hs,ih hn']

/-- Universal exact evaluation of the FROZEN actual inverse-derivative walk.
It is proved directly by the step certificate; Lagrange inversion and the
desired walk/CH values are not hypotheses. -/
theorem wae_actual_walk_evaluation (P : Polynomial ℚ) (N : ℕ) :
    (chExactPoly P N).eval 1=
      (N.factorial:ℚ)*coeff ℚ N (waeE N*(1-X)*waeEval P) := by
  have h := wae_walk_invariant P N N le_rfl
  simp only [Nat.sub_self,waeF,Nat.factorial_zero,Nat.cast_one,one_mul,
    coeff_zero_eq_constantCoeff,map_mul,map_sub,map_one,constantCoeff_X,sub_zero,
    wae_eval_constant] at h
  simpa [waeE] using h

end RWZ
