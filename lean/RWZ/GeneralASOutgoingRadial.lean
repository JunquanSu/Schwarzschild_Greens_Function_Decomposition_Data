import RWZ.GeneralASOutgoingField

namespace RWZ
open Polynomial

theorem as_original_div_scalar (u c t : ℝ) (ht : t≠0) : u-c/t=(t*u-c)/t := by
  apply (eq_div_iff ht).mpr
  rw [sub_mul,div_mul_cancel₀ _ ht]
  ring

theorem as_omega_k_formula {L : ℝ} (hL : 6≤L) (N : ℕ) (hN : 2≤N)
    (hfreq : 3*(N:ℝ)=L*(L-2)) (r : ℝ) (hr : r≠asPole L) :
    asOmega L N r=Real.exp ((N:ℝ)*r)*(asOutgoingK (L-2) N).eval (r-1)/(r-asPole L) := by
  have he := congrArg (fun p : ℝ[X] => p.eval (r-1)) (as_outgoing_k_identification hL N hN hfreq)
  have ht : r-1+asOutgoingC (L-2)=r-asPole L := by rw [as_outgoing_c_shift hL]; ring
  simp only [asOriginalK,eval_sub,eval_mul,eval_add,eval_X,eval_C,eval_comp,ht] at he
  have hz : r-asPole L ≠ 0 := sub_ne_zero.mpr hr
  dsimp [asOmega]
  rw [←he]
  rw [as_original_div_scalar _ _ _ hz]
  ring

theorem as_outgoing_reflection (b : ℝ) (N : ℕ) (hN : 2≤N) (r : ℂ)
    (hr : r≠0) (ht : r-1≠0) :
    asOutgoingR b N r⁻¹ (r-1)⁻¹ =
      (((N:ℝ)*b^2:ℝ):ℂ)*((asOutgoingK b N).map Complex.ofRealHom).eval (r-1)/
        (r*(r-1)^N) := by
  letI : Invertible (r-1) := invertibleOfNonzero ht
  have he := eval₂_reflect_mul_pow Complex.ofRealHom (r-1) (N+1)
    (asOutgoingK b N) (as_outgoing_k_degree b N hN)
  simp only [invOf_eq_inv,← eval_map] at he
  change (asOutgoingB b N).eval (r-1)⁻¹*(r-1)^(N+1)=
    ((asOutgoingK b N).map Complex.ofRealHom).eval (r-1) at he
  dsimp [asOutgoingR]
  apply (eq_div_iff (mul_ne_zero hr (pow_ne_zero _ ht))).mpr
  rw [←he,pow_succ]
  field_simp
  <;> ring

theorem as_outgoing_reflection_real (b : ℝ) (N : ℕ) (hN : 2≤N) (r : ℝ)
    (hr : r≠0) (ht : r-1≠0) :
    asOutgoingR b N (r:ℂ)⁻¹ ((r:ℂ)-1)⁻¹ =
      (((N:ℝ)*b^2*(asOutgoingK b N).eval (r-1)/(r*(r-1)^N):ℝ):ℂ) := by
  have hc : ((asOutgoingK b N).map Complex.ofRealHom).eval ((r:ℂ)-1)=
      Complex.ofReal ((asOutgoingK b N).eval (r-1)) := by
    rw [show (r:ℂ)-1=((r-1:ℝ):ℂ) by push_cast; rfl]
    rw [eval_map]
    exact eval₂_at_apply Complex.ofRealHom (r-1)
  rw [as_outgoing_reflection b N hN (r:ℂ) (Complex.ofReal_ne_zero.mpr hr)
    (by exact_mod_cast ht),hc]
  push_cast
  ring

end RWZ
