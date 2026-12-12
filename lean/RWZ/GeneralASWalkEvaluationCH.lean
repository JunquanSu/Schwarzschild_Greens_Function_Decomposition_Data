import RWZ.GeneralASWalkEvaluationMonomials

namespace RWZ
open Polynomial Finset

/-- Rational evaluation of the actual quadratic seed walk. Every physical
seed input and the whole finite index range remain explicit. -/
theorem wae_actual_seed_square_walk (ell : ℕ) (hell : 2≤ell) (N : ℕ) (hN : 2≤N) :
    (ghcLQ ell+1)^2*(chExactPoly (ghcSeedPolynomial ell*ghcSeedPolynomial ell) N).eval 1=
      9*(N.factorial:ℚ)*(∑ j ∈ range (N-1), (N:ℚ)^j/(j.factorial:ℚ))+
        6*(ghcLQ ell+1)*(N:ℚ)^N := by
  have hp : ghcLQ ell+1≠0 := by have := ghc_LQ_bound ell hell; linarith
  have he : ghcSeedPolynomial ell*ghcSeedPolynomial ell=
      C (((ghcLQ ell-2)/(ghcLQ ell+1))^2)+
      C (2*((ghcLQ ell-2)/(ghcLQ ell+1))*(3/(ghcLQ ell+1)))*X+
      C ((3/(ghcLQ ell+1))^2)*X^2 := by
    dsimp [ghcSeedPolynomial]
    simp only [map_pow,map_mul,map_ofNat,map_div₀,map_sub,map_add]
    ring
  rw [he,wae_walk_add,wae_walk_add,wae_walk_constant _ N (by omega),
    wae_walk_const_mul,wae_walk_const_mul]
  simp only [eval_add,eval_zero,zero_add,eval_mul,eval_C]
  rw [wae_actual_walk_one,wae_actual_walk_two N hN]
  field_simp [hp]
  <;> ring

theorem wae_exp_sum_cast (N : ℕ) :
    ((∑ j ∈ range (N-1), (N:ℚ)^j/(j.factorial:ℚ):ℚ):ℝ)=ghcExpSum N := by
  dsimp [ghcExpSum,ghcExpTerm]
  push_cast
  rfl

theorem wae_LQ_real (ell : ℕ) : (ghcLQ ell:ℝ)=multipoleL ell := by
  simp [ghcLQ,multipoleL]

/-- Actual M1 CH now equals the printed truncated-exponential formula.
No desired coefficient or comparison is a hypothesis. -/
theorem wae_actual_ch_equals_printed (ell : ℕ) (hell : 2≤ell) :
    ghcActualCH ell=ghcPrintedCH ell := by
  let N := removableASIndex ell
  have hN := as_actual_index_ge_two ell hell
  have hq := wae_actual_seed_square_walk ell hell N hN
  have hqr : (multipoleL ell+1)^2*
      ((chExactPoly (ghcSeedPolynomial ell*ghcSeedPolynomial ell) N).eval 1:ℚ)=
      (9:ℝ)*(N.factorial:ℝ)*ghcExpSum N+6*(multipoleL ell+1)*(N:ℝ)^N := by
    have hc := congrArg (fun q : ℚ => (q:ℝ)) hq
    push_cast at hc
    rw [wae_LQ_real] at hc
    simpa [ghcExpSum,ghcExpTerm] using hc
  have hp : multipoleL ell+1≠0 := by have := multipole_L_bound ell hell; linarith
  have hn : (N:ℝ)≠0 := by exact_mod_cast (show N≠0 by dsimp [N]; omega)
  have hf : ((N-1).factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (N-1)
  have he : Real.exp (N:ℝ)≠0 := Real.exp_ne_zero _
  have hfact : (N.factorial:ℝ)=(N:ℝ)*((N-1).factorial:ℝ) := by
    have hs := congrArg (fun j : ℕ => (j:ℝ)) (Nat.factorial_succ (N-1))
    rw [show N-1+1=N by omega] at hs
    push_cast at hs
    exact hs
  have hqs : ((chExactPoly (ghcSeedPolynomial ell*ghcSeedPolynomial ell) N).eval 1:ℚ)=
      ((9:ℝ)*(N.factorial:ℝ)*ghcExpSum N+6*(multipoleL ell+1)*(N:ℝ)^N)/(multipoleL ell+1)^2 := by
    apply (eq_div_iff (pow_ne_zero 2 hp)).mpr
    rw [mul_comm]
    exact hqr
  change -(N:ℝ)*(multipoleL ell+1)^2/2*
    ((chExactPoly (ghcSeedPolynomial ell*ghcSeedPolynomial ell) N).eval 1:ℚ)/
      (N.factorial:ℝ)/Real.exp (N:ℝ)=_
  rw [hqs]
  dsimp [ghcPrintedCH]
  change _= -((9*(N:ℝ)/2)*ghcExpSum N+
    3*(multipoleL ell+1)*(N:ℝ)^N/((N-1).factorial:ℝ))/Real.exp (N:ℝ)
  rw [hfact]
  field_simp [hp,hn,hf,he]
  <;> ring

theorem wae_actual_ch_explicit (ell : ℕ) (hell : 2≤ell) :
    chSelected (multipoleL ell) (removableASIndex ell)=
      (ghcPrintedCH ell:ℂ) := by
  rw [ghc_actual_ch_real ell hell,wae_actual_ch_equals_printed ell hell]

/-- The strict comparison is now for the ACTUAL selected coefficient. -/
theorem wae_actual_comparison (ell : ℕ) (hell : 2≤ell) :
    asOutgoingCO ell<ghcActualCH ell ∧ ghcActualCH ell<0 := by
  constructor
  · rw [wae_actual_ch_equals_printed ell hell]
    exact ghc_co_lt_printed_ch ell hell
  · exact ghc_actual_ch_negative ell hell

theorem wae_actual_w_positive (ell : ℕ) (hell : 2≤ell) : 0<ghcActualW ell := by
  have hc := wae_actual_comparison ell hell
  have ho := as_outgoing_co_negative ell hell
  have hL := multipole_L_bound ell hell
  have hn : (0:ℝ)<(removableASIndex ell:ℝ) := by
    exact_mod_cast removable_as_index_positive ell hell
  dsimp [ghcActualW]
  apply div_pos_of_neg_of_neg
  · exact mul_neg_of_pos_of_neg (mul_pos hn (by linarith)) (sub_neg.mpr hc.1)
  · exact mul_neg_of_pos_of_neg (by linarith) ho

theorem wae_actual_w_nonzero (ell : ℕ) (hell : 2≤ell) : ghcActualW ell≠0 :=
  (wae_actual_w_positive ell hell).ne'

end RWZ
