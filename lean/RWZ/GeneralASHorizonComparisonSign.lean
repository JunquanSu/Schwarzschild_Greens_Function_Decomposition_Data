import RWZ.GeneralASHorizonComparisonJets

namespace RWZ
open Polynomial Finset

theorem ghc_coeff_mul_nonnegative (P Q : Polynomial ℚ)
    (hP : ∀ k, 0≤P.coeff k) (hQ : ∀ k, 0≤Q.coeff k) (k : ℕ) :
    0≤(P*Q).coeff k := by
  rw [coeff_mul]
  apply sum_nonneg
  intro x hx
  exact mul_nonneg (hP x.1) (hQ x.2)

theorem ghc_step_nonnegative (P : Polynomial ℚ) (n : ℕ)
    (hP : ∀ k, 0≤P.coeff k) : ∀ k, 0≤(chExactStep n P).coeff k := by
  intro k
  dsimp [chExactStep]
  rw [coeff_add]
  apply add_nonneg
  · apply ghc_coeff_mul_nonnegative _ P _ hP
    intro j
    rw [coeff_C_mul]
    exact mul_nonneg (Nat.cast_nonneg n) (by simp [coeff_X]; split_ifs <;> norm_num)
  · apply ghc_coeff_mul_nonnegative (X^3) P.derivative
    · intro j
      simp only [coeff_X_pow]
      split_ifs <;> norm_num
    · intro j
      rw [coeff_derivative]
      exact mul_nonneg (hP _) (by positivity)

theorem ghc_step_positive_coefficient (P : Polynomial ℚ) (n d : ℕ)
    (hd : 1≤d) (hP : ∀ k, 0≤P.coeff k) (hp : 0<P.coeff d) :
    0<(chExactStep n P).coeff (d+2) := by
  have he : (chExactStep n P).coeff (d+2)=
      (n:ℚ)*P.coeff (d+1)+(d:ℚ)*P.coeff d := by
    simp only [chExactStep,coeff_add,mul_assoc,coeff_C_mul]
    rw [show d+2=(d+1)+1 by omega,coeff_X_mul]
    rw [coeff_X_pow_mul',if_pos (show 3≤d+1+1 by omega),coeff_derivative]
    simp only [show d+1+1-3+1=d by omega]
    have hc : ((d+1+1-3:ℕ):ℚ)+1=(d:ℚ) := by
      exact_mod_cast (show d+1+1-3+1=d by omega)
    rw [hc]
    ring
  rw [he]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (hP _))
    (mul_pos (by exact_mod_cast (show 0<d by omega)) hp)

theorem ghc_jet_positive_coefficient (P : Polynomial ℚ)
    (hP : ∀ k, 0≤P.coeff k) (hp : 0<P.coeff 2) (n : ℕ) :
    (∀ k, 0≤(chExactPoly P n).coeff k) ∧
      0<(chExactPoly P n).coeff (2+2*n) := by
  induction n with
  | zero => simpa only [chExactPoly,Nat.mul_zero,Nat.add_zero] using And.intro hP hp
  | succ n ih =>
    constructor
    · exact ghc_step_nonnegative _ n ih.1
    · convert ghc_step_positive_coefficient _ n (2+2*n) (by omega) ih.1 ih.2 using 1

theorem ghc_eval_one_positive (P : Polynomial ℚ) (hP : ∀ k, 0≤P.coeff k)
    (k : ℕ) (hp : 0<P.coeff k) : 0<P.eval 1 := by
  rw [eval_eq_sum]
  simp only [Polynomial.sum,one_pow,mul_one]
  apply sum_pos'
  · intro j hj
    exact hP j
  · exact ⟨k,mem_support_iff.mpr hp.ne',hp⟩

theorem ghc_LQ_bound (ell : ℕ) (hell : 2≤ell) : 6≤ghcLQ ell := by
  have he : (2:ℚ)≤(ell:ℚ) := by exact_mod_cast hell
  dsimp [ghcLQ]
  nlinarith

theorem ghc_seed_square_positive (ell : ℕ) (hell : 2≤ell) :
    (∀ k, 0≤(ghcSeedPolynomial ell*ghcSeedPolynomial ell).coeff k) ∧
      0<(ghcSeedPolynomial ell*ghcSeedPolynomial ell).coeff 2 := by
  have hL := ghc_LQ_bound ell hell
  have h0 : 0≤(ghcLQ ell-2)/(ghcLQ ell+1) :=
    div_nonneg (by linarith) (by linarith)
  have h1 : 0<3/(ghcLQ ell+1) := div_pos (by norm_num) (by linarith)
  have hp : ∀ k, 0≤(ghcSeedPolynomial ell).coeff k := by
    intro k
    simp only [ghcSeedPolynomial,coeff_add,coeff_C,coeff_C_mul,coeff_X]
    split_ifs <;> linarith
  constructor
  · exact ghc_coeff_mul_nonnegative _ _ hp hp
  · have he : (ghcSeedPolynomial ell*ghcSeedPolynomial ell).coeff 2=
        (3/(ghcLQ ell+1))^2 := by
      rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      norm_num [sum_range_succ,ghcSeedPolynomial,coeff_X]
      ring
    rw [he]
    positivity

theorem ghc_actual_ch_negative (ell : ℕ) (hell : 2≤ell) : ghcActualCH ell<0 := by
  have hs := ghc_seed_square_positive ell hell
  have hj := ghc_jet_positive_coefficient _ hs.1 hs.2 (removableASIndex ell)
  have hp := ghc_eval_one_positive _ hj.1 _ hj.2
  have hpr : (0:ℝ)<((chExactPoly (ghcSeedPolynomial ell*ghcSeedPolynomial ell)
      (removableASIndex ell)).eval 1:ℚ) := by exact_mod_cast hp
  have hn : (0:ℝ)<(removableASIndex ell:ℝ) := by
    exact_mod_cast removable_as_index_positive ell hell
  have hL := multipole_L_bound ell hell
  dsimp [ghcActualCH]
  apply div_neg_of_neg_of_pos _ (Real.exp_pos _)
  apply div_neg_of_neg_of_pos _ (by exact_mod_cast Nat.factorial_pos (removableASIndex ell))
  apply mul_neg_of_neg_of_pos _ hpr
  apply div_neg_of_neg_of_pos _ (by norm_num)
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hn) (sq_pos_of_pos (by linarith))

end RWZ
