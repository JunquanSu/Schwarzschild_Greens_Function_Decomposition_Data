import RWZ.GeneralASHorizonComparisonJets

namespace RWZ
open Polynomial

/-- Every finite matrix input for the ordered inverse-jet product. Row k
receives n times column k-1 and (k-2) times column k-2. -/
theorem ghc_step_all_coefficients (P : Polynomial ℚ) (n k : ℕ) :
    (chExactStep n P).coeff k=
      (if 1≤k then (n:ℚ)*P.coeff (k-1) else 0)+
      (if 3≤k then (k-2:ℕ)*P.coeff (k-2) else 0) := by
  simp only [chExactStep,coeff_add,mul_assoc,coeff_C_mul]
  nth_rw 1 [←pow_one (X:Polynomial ℚ)]
  rw [coeff_X_pow_mul',coeff_X_pow_mul']
  by_cases h1 : 1≤k
  · rw [if_pos h1,if_pos h1]
    by_cases h3 : 3≤k
    · rw [if_pos h3,if_pos h3,coeff_derivative]
      have hi : k-3+1=k-2 := by omega
      rw [hi]
      have hc : ((k-3:ℕ):ℚ)+1=((k-2:ℕ):ℚ) := by exact_mod_cast hi
      rw [hc]
      ring
    · rw [if_neg h3,if_neg h3,add_zero]
  · have h3 : ¬3≤k := by omega
    simp [h1,h3]

theorem ghc_step_degree_bound (P : Polynomial ℚ) (n : ℕ) :
    (chExactStep n P).natDegree≤P.natDegree+3 := by
  have h1 : (C (n:ℚ)*X*P).natDegree≤P.natDegree+1 := by
    have ha := natDegree_mul_le (p:=C (n:ℚ)*X) (q:=P)
    have hb := natDegree_mul_le (p:=C (n:ℚ)) (q:=X)
    simp only [natDegree_C,natDegree_X] at hb
    omega
  have h2 : (X^3*P.derivative).natDegree≤P.natDegree+3 := by
    have ha := natDegree_mul_le (p:=(X:Polynomial ℚ)^3) (q:=P.derivative)
    have hb := natDegree_derivative_le P
    norm_num only [natDegree_X_pow] at ha
    omega
  exact (natDegree_add_le _ _).trans (max_le (by omega) h2)

/-- At every intermediate order n<=N, dimension 3N+3 loses no coefficient
for a quadratic input. This makes the printed finite matrix product exact. -/
theorem ghc_jet_degree_bound (P : Polynomial ℚ) (hP : P.natDegree≤2) (n : ℕ) :
    (chExactPoly P n).natDegree≤2+3*n := by
  induction n with
  | zero => simpa [chExactPoly] using hP
  | succ n ih =>
    have hs := ghc_step_degree_bound (chExactPoly P n) n
    change (chExactStep n (chExactPoly P n)).natDegree≤2+3*(n+1)
    omega

theorem ghc_seed_square_degree (ell : ℕ) :
    (ghcSeedPolynomial ell*ghcSeedPolynomial ell).natDegree≤2 := by
  have hs : (ghcSeedPolynomial ell).natDegree≤1 := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · simp
    · exact (natDegree_mul_le).trans (by simp)
  exact (natDegree_mul_le).trans (by omega)

end RWZ
