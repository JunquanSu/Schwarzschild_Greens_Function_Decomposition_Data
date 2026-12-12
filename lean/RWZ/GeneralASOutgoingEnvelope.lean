import RWZ.GeneralASOutgoingSign
import Mathlib.Algebra.Polynomial.Reverse

namespace RWZ
open Polynomial Finset

theorem as_exp_trunc_degree (v : ℝ) (n : ℕ) : (asExpTrunc v n).natDegree ≤ n := by
  induction n with
  | zero => simp [asExpTrunc,asExpCoefficient]
  | succ n ih =>
    have hs : asExpTrunc v (n+1)=asExpTrunc v n+C (asExpCoefficient v (n+1))*X^(n+1) := by
      simp only [asExpTrunc,sum_range_succ]
    rw [hs]
    exact natDegree_add_le_of_degree_le (by omega)
      ((natDegree_C_mul_le _ _).trans (by simp))

theorem as_outgoing_k_lower_degree (b : ℝ) (N : ℕ) (hN : 2 ≤ N) :
    (C (asHorizonFactor b N)*(X+C (asOutgoingC b))*asExpTrunc (N:ℝ) (N-1)+
      C (asOutgoingAlpha b (N:ℝ))*X^N).natDegree ≤ N := by
  apply natDegree_add_le_of_degree_le
  · have h1 := natDegree_mul_le (p := C (asHorizonFactor b N)*(X+C (asOutgoingC b)))
      (q := asExpTrunc (N:ℝ) (N-1))
    have h2 : (C (asHorizonFactor b N)*(X+C (asOutgoingC b))).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans (by simp)
    have h3 := as_exp_trunc_degree (N:ℝ) (N-1)
    omega
  · exact (natDegree_C_mul_le _ _).trans (by simp)

theorem as_outgoing_k_degree (b : ℝ) (N : ℕ) (hN : 2 ≤ N) :
    (asOutgoingK b N).natDegree ≤ N+1 := by
  exact natDegree_add_le_of_degree_le (by have := as_outgoing_k_lower_degree b N hN; omega)
    ((natDegree_C_mul_le _ _).trans (by simp))

theorem as_outgoing_k_top (b : ℝ) (N : ℕ) (hN : 2 ≤ N) :
    (asOutgoingK b N).coeff (N+1)=asOutgoingBeta b (N:ℝ) := by
  have hz := coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt (as_outgoing_k_lower_degree b N hN) (Nat.lt_succ_self N))
  change ((C (asHorizonFactor b N)*(X+C (asOutgoingC b))*asExpTrunc (N:ℝ) (N-1)+
    C (asOutgoingAlpha b (N:ℝ))*X^N)+C (asOutgoingBeta b (N:ℝ))*X^(N+1)).coeff (N+1)=_
  rw [coeff_add,hz,coeff_C_mul,coeff_X_pow_self,zero_add,mul_one]

/-- Reflect at the fixed degree N+1, even when coefficients happen to vanish.
Its input coefficient j is exactly K.coeff(N+1-j), j=0,...,N+1. -/
noncomputable def asOutgoingB (b : ℝ) (N : ℕ) : ℂ[X] :=
  (reflect (N+1) (asOutgoingK b N)).map Complex.ofRealHom

theorem as_outgoing_b_coeff (b : ℝ) (N j : ℕ) (hj : j≤N+1) :
    (asOutgoingB b N).coeff j=Complex.ofReal ((asOutgoingK b N).coeff (N+1-j)) := by
  simp only [asOutgoingB,coeff_map,coeff_reflect,revAt_le hj,Complex.ofRealHom_eq_coe]

theorem as_outgoing_b_zero (b : ℝ) (N : ℕ) (hN : 2 ≤ N) :
    (asOutgoingB b N).eval 0=(asOutgoingBeta b (N:ℝ):ℂ) := by
  rw [← coeff_zero_eq_eval_zero]
  simp only [asOutgoingB,coeff_map,coeff_reflect,revAt_zero,
    as_outgoing_k_top b N hN,Complex.ofRealHom_eq_coe]

noncomputable def asOutgoingR (b : ℝ) (N : ℕ) (u v : ℂ) : ℂ :=
  ((N:ℝ)*b^2:ℝ)*(1-u)*(asOutgoingB b N).eval v
noncomputable def asOutgoingS (b : ℝ) (N : ℕ) (u v : ℂ) : ℂ :=
  ((N:ℝ)*b^2:ℝ)*(-(u^3-u^2)*(asOutgoingB b N).eval v+
    (1-u)*(asOutgoingB b N).derivative.eval v*(-u*v))
noncomputable def asOutgoingT (b : ℝ) (N : ℕ) (u v : ℂ) : ℂ :=
  ((N:ℝ)*b^2:ℝ)*(-(3*u^2-2*u)*(u^3-u^2)*(asOutgoingB b N).eval v-
    2*(u^3-u^2)*(asOutgoingB b N).derivative.eval v*(-u*v)+
    (1-u)*((asOutgoingB b N).derivative.derivative.eval v*(-u*v)^2+
      (asOutgoingB b N).derivative.eval v*(-(u^3-u^2)*v-u*(-u*v))))

theorem as_outgoing_r_zero {b : ℝ} (hb : 0 < b) (N : ℕ) (hN : 2 ≤ N) :
    asOutgoingR b N 0 0=1 := by
  rw [asOutgoingR,as_outgoing_b_zero b N hN]
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N≠0 by omega)
  have hb0 : b ≠ 0 := hb.ne'
  have hnC : (N:ℂ) ≠ 0 := by exact_mod_cast (show N≠0 by omega)
  have hbC : (b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb0
  simp only [sub_zero,mul_one,asOutgoingBeta,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_mul,Complex.ofReal_pow]
  field_simp [hnC,hbC]

theorem as_outgoing_s_zero (b : ℝ) (N : ℕ) : asOutgoingS b N 0 0=0 := by simp [asOutgoingS]

theorem as_outgoing_envelope_derivative {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] [IsScalarTower 𝕜 ℂ ℂ] {f g : 𝕜 → ℂ} {x : 𝕜} {u v : ℂ}
    (b : ℝ) (N : ℕ) (hf : HasDerivAt f (u^3-u^2) x) (hg : HasDerivAt g (-u*v) x)
    (hu : f x=u) (hv : g x=v) :
    HasDerivAt (fun y => asOutgoingR b N (f y) (g y)) (asOutgoingS b N u v) x := by
  have hp := ((asOutgoingB b N).hasDerivAt (g x)).scomp x hg
  convert (((hf.const_sub 1).mul hp).const_mul (((N:ℝ)*b^2:ℝ):ℂ)) using 1
  · funext y; dsimp [asOutgoingR]; ring
  · dsimp [asOutgoingS,Function.comp_def]
    rw [hu,hv]
    ring

theorem as_outgoing_envelope_second {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] [IsScalarTower 𝕜 ℂ ℂ] {f g : 𝕜 → ℂ} {x : 𝕜} {u v : ℂ}
    (b : ℝ) (N : ℕ) (hf : HasDerivAt f (u^3-u^2) x) (hg : HasDerivAt g (-u*v) x)
    (hu : f x=u) (hv : g x=v) :
    HasDerivAt (fun y => asOutgoingS b N (f y) (g y)) (asOutgoingT b N u v) x := by
  have hp := ((asOutgoingB b N).hasDerivAt (g x)).scomp x hg
  have hpp := ((asOutgoingB b N).derivative.hasDerivAt (g x)).scomp x hg
  have h2 := hf.mul hf
  have h3 := h2.mul hf
  have hd := h3.sub h2
  have hprod := ((hf.neg).mul hg)
  have hh := ((hd.neg.mul hp).add (((hf.const_sub 1).mul hpp).mul hprod)).const_mul
    (((N:ℝ)*b^2:ℝ):ℂ)
  convert hh using 1
  · funext y; dsimp [asOutgoingS]; ring
  · dsimp [asOutgoingT,Function.comp_def]
    rw [hu,hv]
    ring

end RWZ
