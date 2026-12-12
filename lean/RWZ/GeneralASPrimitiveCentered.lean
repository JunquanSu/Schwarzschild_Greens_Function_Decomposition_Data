import RWZ.GeneralASPrimitiveIndex

namespace RWZ
open Polynomial

/-- In the centered coordinate t=r-a, coefficients are p_(j+2)/b². -/
noncomputable def asCenteredTail (P : ℝ[X]) (a b : ℝ) : ℝ[X] :=
  C (b^2)⁻¹*(taylor a P).divX.divX

theorem as_centered_tail_coeff (P : ℝ[X]) (a b : ℝ) (j : ℕ) :
    (asCenteredTail P a b).coeff j = (b^2)⁻¹*(taylor a P).coeff (j+2) := by
  simp [asCenteredTail,coeff_C_mul,coeff_divX]

theorem as_centered_decomposition (P : ℝ[X]) (a b r : ℝ) (hb : b ≠ 0) :
    P.eval r = P.eval a+(derivative P).eval a*(r-a)+
      b^2*(r-a)^2*(asCenteredTail P a b).eval (r-a) := by
  have h0 := congrArg (fun p : ℝ[X] => p.eval (r-a)) (X_mul_divX_add (taylor a P))
  have h1 := congrArg (fun p : ℝ[X] => p.eval (r-a)) (X_mul_divX_add (taylor a P).divX)
  simp only [eval_add,eval_mul,eval_X,eval_C,taylor_eval_sub,taylor_coeff_zero,
    coeff_divX,zero_add,taylor_coeff_one] at h0 h1
  simp only [asCenteredTail,eval_mul,eval_C]
  have hh : b^2*(b^2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hb)
  linear_combination -h0-(r-a)*h1-
    (r-a)^2*((taylor a P).divX.divX.eval (r-a))*hh

theorem as_centered_tail_degree (P : ℝ[X]) (a b : ℝ) (n : ℕ)
    (hP : P.natDegree ≤ n+2) : (asCenteredTail P a b).natDegree ≤ n := by
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_divX_eq_natDegree_tsub_one,natDegree_divX_eq_natDegree_tsub_one,
    natDegree_taylor]
  omega

theorem as_numerator_degree (N : ℕ) (hN : 2 ≤ N) : (asNumerator N).natDegree ≤ N+2 := by
  have h1 : (X-1 : ℝ[X]).natDegree ≤ 1 := by
    simpa using (natDegree_sub_le (p := (X:ℝ[X])) (q := 1))
  have h2 := natDegree_pow_le_of_le (N-1) h1
  have h3 : (X^3 : ℝ[X]).natDegree = 3 := by simp
  have h := natDegree_mul_le (p := (X-1:ℝ[X])^(N-1)) (q := X^3)
  dsimp [asNumerator]
  omega

end RWZ
