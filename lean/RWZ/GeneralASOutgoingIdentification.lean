import RWZ.GeneralASOutgoingPolynomial

namespace RWZ
open Polynomial

noncomputable def asOriginalK (L : ℝ) (N : ℕ) : ℝ[X] :=
  (X+C (asOutgoingC (L-2)))*
    ((asFiniteInverse (N:ℝ) N (asCenteredTail (asNumerator N) (asPole L) (L-2))).comp
      (X+C (asOutgoingC (L-2))))-
        C ((asNumerator N).eval (asPole L)/(L-2)^2)

theorem as_outgoing_c_shift {L : ℝ} (hL : 6 ≤ L) : asOutgoingC (L-2)=1-asPole L := by
  have hb : L-2 ≠ 0 := by linarith
  dsimp [asOutgoingC,asPole]
  field_simp
  <;> ring

theorem as_original_scalar (v b t u w q c d p : ℝ) (hb : b ≠ 0)
    (hi : w+v*u=q) (hz : d+v*c=0) (hp : p=c+d*t+b^2*t^2*q) :
    t*(u+t*w)+(v*t-1)*(t*u-c/b^2)=p/b^2 := by
  have hw : w=q-v*u := by linarith
  have hd : d= -v*c := by linarith
  rw [hw,hp,hd]
  field_simp
  <;> ring

theorem as_original_k_equation {L : ℝ} (hL : 6 ≤ L) (N : ℕ) (hN : 2 ≤ N)
    (hfreq : 3*(N:ℝ)=L*(L-2)) :
    asKOperator (N:ℝ) (asOutgoingC (L-2)) (asOriginalK L N)=
      C ((L-2)^2)⁻¹*X^(N-1)*(X+1)^3 := by
  let b := L-2
  let a := asPole L
  let c := asOutgoingC b
  let P := asNumerator N
  let Q := asCenteredTail P a b
  let A := asFiniteInverse (N:ℝ) N Q
  have hb : b ≠ 0 := by dsimp [b]; linarith
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hA := as_finite_inverse_identity hn N Q
    (as_centered_tail_degree P a b N (as_numerator_degree N hN))
  have hz : (derivative P).eval a+(N:ℝ)*P.eval a=0 := as_vanished_residue hL N hN hfreq
  apply Polynomial.funext
  intro r
  have hr : r+1-a=r+c := by rw [show c=1-a from as_outgoing_c_shift hL]; ring
  have he := congrArg (fun p : ℝ[X] => p.eval (r+c)) hA
  simp only [eval_add,eval_mul,eval_C] at he
  have hp := as_centered_decomposition P a b (r+1) hb
  rw [hr] at hp
  have hbal := as_original_scalar (N:ℝ) b (r+c) (A.eval (r+c))
    ((derivative A).eval (r+c)) (Q.eval (r+c)) (P.eval a)
    ((derivative P).eval a) (P.eval (r+1)) hb he hz hp
  change (asKOperator (N:ℝ) c
    ((X+C c)*A.comp (X+C c)-C (P.eval a/b^2))).eval r = _
  simp only [asKOperator,derivative_sub,derivative_mul,derivative_add,derivative_comp,
    derivative_X,derivative_C,add_zero,mul_one,one_mul,sub_zero,eval_add,eval_sub,
    eval_mul,eval_comp,eval_X,eval_C,eval_one,eval_pow]
  have hPe : P.eval (r+1)=r^(N-1)*(r+1)^3 := by simp [P,asNumerator]
  rw [hPe] at hbal
  convert hbal using 1 <;> ring

theorem as_outgoing_k_identification {L : ℝ} (hL : 6 ≤ L) (N : ℕ) (hN : 2 ≤ N)
    (hfreq : 3*(N:ℝ)=L*(L-2)) : asOriginalK L N=asOutgoingK (L-2) N := by
  apply as_k_operator_injective (c := asOutgoingC (L-2))
    (show (N:ℝ) ≠ 0 by exact_mod_cast (show N ≠ 0 by omega))
  rw [as_original_k_equation hL N hN hfreq,
    as_outgoing_k_equation (by linarith : 0<L-2) N hN (by nlinarith [hfreq])]

theorem as_omega_one_factor {L : ℝ} (hL : 6 ≤ L) (N : ℕ) (hN : 2 ≤ N)
    (hfreq : 3*(N:ℝ)=L*(L-2)) :
    asOmega L N 1=Real.exp (N:ℝ)*asHorizonFactor (L-2) N := by
  have hc : asOutgoingC (L-2) ≠ 0 := by
    have hb : 0<L-2 := by linarith
    exact div_ne_zero (by positivity) hb.ne'
  have he := congrArg (fun p : ℝ[X] => p.eval 0) (as_outgoing_k_identification hL N hN hfreq)
  simp only [asOriginalK,asOutgoingK,eval_sub,eval_add,eval_mul,eval_comp,eval_X,eval_C,
    zero_add,eval_pow,zero_pow (show N≠0 by omega),zero_pow (show N+1≠0 by omega),
    mul_zero,add_zero,as_exp_trunc_zero,mul_one] at he
  rw [as_outgoing_c_shift hL] at he
  dsimp [asOmega]
  simp only [mul_one]
  have ht : 1-asPole L ≠ 0 := by simpa [as_outgoing_c_shift hL] using hc
  congr 1
  apply mul_right_cancel₀ ht
  rw [sub_mul,div_mul_cancel₀ _ ht]
  linear_combination he

end RWZ
