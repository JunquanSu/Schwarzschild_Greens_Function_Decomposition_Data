import RWZ.GeneralASPrimitiveCentered
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace RWZ
open Polynomial

noncomputable def asOmega (L : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  Real.exp ((N:ℝ)*r)*
    ((asFiniteInverse (N:ℝ) N (asCenteredTail (asNumerator N) (asPole L) (L-2))).eval
      (r-asPole L) - ((asNumerator N).eval (asPole L)/(L-2)^2)/(r-asPole L))

noncomputable def asRadialDensity (L : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  Real.exp ((N:ℝ)*r)*(r-1)^(N-1)*r^3/((L-2)^2*(r-asPole L)^2)

theorem as_scalar_balance (v b t c d q u w p : ℝ) (hb : b ≠ 0) (ht : t ≠ 0)
    (hi : w+v*u=q) (hz : d+v*c=0) (hp : p=c+d*t+b^2*t^2*q) :
    v*(u-c/b^2/t)+(w-(-c/b^2)/t^2) = p/(b^2*t^2) := by
  have hw : w=q-v*u := by linarith
  have hd : d= -v*c := by linarith
  rw [hw,hp,hd]
  field_simp
  <;> ring

theorem as_omega_derivative {L : ℝ} (hL : 6 ≤ L) (N : ℕ) (hN : 2 ≤ N)
    (hfreq : 3*(N:ℝ)=L*(L-2)) (r : ℝ) (hr : r ≠ asPole L) :
    HasDerivAt (asOmega L N) (asRadialDensity L N r) r := by
  let a := asPole L
  let b := L-2
  let P := asNumerator N
  let Q := asCenteredTail P a b
  let A := asFiniteInverse (N:ℝ) N Q
  have hb : b ≠ 0 := by dsimp [b]; linarith
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have ht : r-a ≠ 0 := sub_ne_zero.mpr hr
  have hA : derivative A+C (N:ℝ)*A=Q :=
    as_finite_inverse_identity hn _ _ (as_centered_tail_degree P a b N (as_numerator_degree N hN))
  have he := congrArg (fun p : ℝ[X] => p.eval (r-a)) hA
  simp only [eval_add,eval_mul,eval_C] at he
  have hz := as_vanished_residue hL N hN hfreq
  have hp := as_centered_decomposition P a b r hb
  have hd := (((hasDerivAt_id r).const_mul (N:ℝ)).exp).mul
    (((A.hasDerivAt (r-a)).comp r ((hasDerivAt_id r).sub_const a)).sub
      ((hasDerivAt_const r (P.eval a/b^2)).div ((hasDerivAt_id r).sub_const a) ht))
  convert hd using 1
  have hdensity : asRadialDensity L N r =
      Real.exp ((N:ℝ)*r)*P.eval r/(b^2*(r-a)^2) := by
    simp [asRadialDensity,P,asNumerator,a,b,mul_assoc]
  rw [hdensity]
  symm
  simp only [Function.comp_apply,id_eq,mul_one,zero_mul,zero_sub,one_pow]
  have hz' : (derivative P).eval a+(N:ℝ)*P.eval a=0 := hz
  change _ = Real.exp ((N:ℝ)*r)*P.eval r/(b^2*(r-a)^2)
  calc
    _ = Real.exp ((N:ℝ)*r)*((N:ℝ)*(A.eval (r-a)-P.eval a/b^2/(r-a))+
        ((derivative A).eval (r-a)-(-P.eval a/b^2)/(r-a)^2)) := by ring
    _ = _ := by
      rw [as_scalar_balance (N:ℝ) b (r-a) (P.eval a) ((derivative P).eval a)
        (Q.eval (r-a)) (A.eval (r-a)) ((derivative A).eval (r-a)) (P.eval r) hb ht he hz' hp]
      ring

theorem as_actual_omega_derivative (ell : ℕ) (hell : 2 ≤ ell) (r : ℝ)
    (hr : r ≠ asPole (multipoleL ell)) :
    HasDerivAt (asOmega (multipoleL ell) (removableASIndex ell))
      (asRadialDensity (multipoleL ell) (removableASIndex ell) r) r :=
  as_omega_derivative (multipole_L_bound ell hell) _ (as_actual_index_ge_two ell hell)
    (as_actual_index_relation ell) r hr

end RWZ
