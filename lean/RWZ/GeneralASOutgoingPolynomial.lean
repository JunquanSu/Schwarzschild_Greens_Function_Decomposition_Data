import RWZ.GeneralASOutgoingAlgebra

namespace RWZ
open Polynomial Finset

noncomputable def asOutgoingC (b : ℝ) : ℝ := (b+3)/b
noncomputable def asOutgoingDelta (b : ℝ) : ℝ := 3/(b^2*(b+3))
noncomputable def asOutgoingAlpha (b v : ℝ) : ℝ :=
  ((2-asOutgoingC b)/b^2-asOutgoingDelta b)/v
noncomputable def asOutgoingBeta (b v : ℝ) : ℝ := 1/(v*b^2)
noncomputable def asHorizonFactor (b : ℝ) (N : ℕ) : ℝ :=
  asOutgoingDelta b/((N:ℝ)*asExpCoefficient (N:ℝ) (N-1))
noncomputable def asOutgoingK (b : ℝ) (N : ℕ) : ℝ[X] :=
  C (asHorizonFactor b N)*(X+C (asOutgoingC b))*asExpTrunc (N:ℝ) (N-1)+
    C (asOutgoingAlpha b (N:ℝ))*X^N+C (asOutgoingBeta b (N:ℝ))*X^(N+1)

theorem as_outgoing_factor_cancel (b : ℝ) (N : ℕ) (hN : 2 ≤ N) :
    asHorizonFactor b N*(N:ℝ)*asExpCoefficient (N:ℝ) (N-1)=asOutgoingDelta b := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hf : ((N-1).factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (N-1)
  have he : asExpCoefficient (N:ℝ) (N-1) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hn)) hf
  dsimp [asHorizonFactor]
  field_simp
  <;> ring

theorem as_outgoing_balance_coefficients {b v : ℝ} (hb : 0 < b) (hv : v ≠ 0)
    (hfreq : 3*v=b*(b+2)) :
    v*asOutgoingBeta b v=1/b^2 ∧
    asOutgoingDelta b+v*asOutgoingAlpha b v+v*(1+asOutgoingC b)*asOutgoingBeta b v=3/b^2 ∧
    2*asOutgoingC b*asOutgoingDelta b+(v-1+v*asOutgoingC b)*asOutgoingAlpha b v+
      asOutgoingC b*(v+1)*asOutgoingBeta b v=3/b^2 ∧
    asOutgoingDelta b*(asOutgoingC b)^2+v*asOutgoingC b*asOutgoingAlpha b v=1/b^2 := by
  have hb0 : b ≠ 0 := hb.ne'
  have hb3 : b+3 ≠ 0 := by positivity
  refine ⟨?_,?_,?_,?_⟩
  · dsimp [asOutgoingBeta]; field_simp
  · dsimp [asOutgoingDelta,asOutgoingAlpha,asOutgoingBeta,asOutgoingC]
    field_simp
    <;> ring
  · have hr : 2*asOutgoingC b*asOutgoingDelta b+(v-1+v*asOutgoingC b)*asOutgoingAlpha b v+
        asOutgoingC b*(v+1)*asOutgoingBeta b v-3/b^2 =
        9*(b*(b+2)-3*v)/(b^4*(b+3)*v) := by
      dsimp [asOutgoingDelta,asOutgoingAlpha,asOutgoingBeta,asOutgoingC]
      field_simp
      <;> ring
    rw [← hfreq] at hr
    norm_num at hr
    linarith
  · dsimp [asOutgoingDelta,asOutgoingAlpha,asOutgoingBeta,asOutgoingC]
    field_simp
    <;> ring

theorem as_outgoing_k_equation {b : ℝ} (hb : 0 < b) (N : ℕ) (hN : 2 ≤ N)
    (hfreq : 3*(N:ℝ)=b*(b+2)) :
    asKOperator (N:ℝ) (asOutgoingC b) (asOutgoingK b N) =
      C (b^2)⁻¹*X^(N-1)*(X+1)^3 := by
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hc := as_outgoing_balance_coefficients hb hn hfreq
  apply Polynomial.funext
  intro r
  have he := congrArg (fun p : ℝ[X] => p.eval r) (as_exp_trunc_identity (N:ℝ) (N-1))
  simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X] at he
  have hpow : r^N=r^(N-1)*r := by rw [← pow_succ]; congr 1; omega
  have hpow1 : r^(N+1)=r^(N-1)*r^2 := by rw [← pow_add]; congr 1; omega
  have hcast : ((N:ℕ):ℝ) = (N:ℝ) := rfl
  simp only [asKOperator,asOutgoingK,derivative_add,derivative_mul,derivative_C,
    derivative_X,derivative_X_pow,zero_mul,zero_add,add_zero,one_mul,derivative_C_mul,
    eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X,eval_one,
    Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  rw [hpow,hpow1]
  have hi : (N:ℝ)*asExpCoefficient (N:ℝ) (N-1)*r^(N-1) =
      (derivative (asExpTrunc (N:ℝ) (N-1))).eval r+
        (N:ℝ)*(asExpTrunc (N:ℝ) (N-1)).eval r := he.symm
  have hf := as_outgoing_factor_cancel b N hN
  rcases hc with ⟨hc3,hc2,hc1,hc0⟩
  linear_combination asHorizonFactor b N*(r+asOutgoingC b)^2*he+
    r^(N-1)*(r+asOutgoingC b)^2*hf+
    r^(N-1)*r^3*hc3+r^(N-1)*r^2*hc2+r^(N-1)*r*hc1+r^(N-1)*hc0

end RWZ
