import RWZ.GeneralASStokesResiduesCoefficients

namespace RWZ
open Finset

/-- Real coefficient of exp(N) in the actual horizon residue. -/
noncomputable def gsrOneScale (b : ℝ) (N : ℕ) : ℝ :=
  ((N:ℝ)*b^2)^2*(asHorizonFactor b N^2*(asOutgoingC b-1)^2*ghcExpSum N+
    2*asHorizonFactor b N*asOutgoingC b*(2-asOutgoingC b)/((N:ℝ)*b^2))

theorem gsr_alpha_cancellation (b : ℝ) (N : ℕ) (hN : 2≤N) (he : Even N) :
    asOutgoingAlpha b (N:ℝ)-asHorizonFactor b N*((N:ℝ)^N/(N.factorial:ℝ))=
      (2-asOutgoingC b)/((N:ℝ)*b^2) := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast (show N≠0 by omega)
  have hcoef : asExpCoefficient (N:ℝ) (N-1)= -((N:ℝ)^N/(N.factorial:ℝ)) := by
    simpa only [asExpCoefficient,gsrExp,PowerSeries.coeff_mk] using gsr_exp_previous N (by omega) he
  have hf := as_outgoing_factor_cancel b N hN
  rw [hcoef] at hf
  have hd : asHorizonFactor b N*((N:ℝ)^N/(N.factorial:ℝ))= -asOutgoingDelta b/(N:ℝ) := by
    apply (eq_div_iff hn).mpr
    nlinarith only [hf]
  rw [hd]
  dsimp [asOutgoingAlpha]
  ring

theorem gsr_factorial_previous (N : ℕ) (hN : 0<N) :
    (N.factorial:ℝ)=(N:ℝ)*((N-1).factorial:ℝ) := by
  have he : N=(N-1)+1 := by omega
  conv_lhs => rw [he,Nat.factorial_succ]
  push_cast
  congr 1
  exact_mod_cast (show N-1+1=N by omega)

theorem gsr_scale_factorization {b : ℝ} (hb : 0<b) (N : ℕ) (hN : 2≤N) (he : Even N) :
    gsrOneScale b N=
      (3*(N.factorial:ℝ)/((N:ℝ)^N*b^2*(b+3)))*
      (27*(N.factorial:ℝ)*ghcExpSum N/((N:ℝ)^N*(b+3))-2*(b^2-9)) := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast (show N≠0 by omega)
  have hp : (N:ℝ)^N≠0 := pow_ne_zero _ hn
  have hb0 := hb.ne'
  have hb3 : b+3≠0 := by positivity
  rw [gsrOneScale,as_horizon_factor_explicit hb N hN he,gsr_factorial_previous N (by omega)]
  dsimp [asOutgoingC]
  field_simp
  <;> ring

theorem gsr_factorial_sum_bound (N : ℕ) (hN : 2≤N) :
    (N.factorial:ℝ)*ghcExpSum N/(N:ℝ)^N<(N:ℝ) := by
  have hn : (0:ℝ)<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp : (0:ℝ)<(N:ℝ)^N := pow_pos hn _
  have hf : (0:ℝ)<((N-1).factorial:ℝ) := by positivity
  have hs := (lt_div_iff₀ hf).mp (ghc_exp_sum_bound N hN)
  rw [gsr_factorial_previous N (by omega)]
  apply (div_lt_iff₀ hp).mpr
  nlinarith only [mul_lt_mul_of_pos_left hs hn]

theorem gsr_large_b_bound {b : ℝ} (hb : 10≤b) {v : ℝ} (hv : 3*v=b*(b+2)) :
    27*v<2*(b+3)*(b^2-9) := by
  have h3 : 10*b^2≤b^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg b)]
  have h2 : 10*b≤b^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (by linarith : 0≤b)]
  nlinarith

theorem gsr_scale_negative_large {b : ℝ} (hb : 10≤b) (N : ℕ) (hN : 2≤N) (he : Even N)
    (hv : 3*(N:ℝ)=b*(b+2)) : gsrOneScale b N<0 := by
  have hb0 : 0<b := by linarith
  have hn : (0:ℝ)<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hs := gsr_factorial_sum_bound N hN
  have hc := gsr_large_b_bound hb hv
  have hph : 0<b+3 := by linarith
  have hrat : 27*(N.factorial:ℝ)*ghcExpSum N/((N:ℝ)^N*(b+3))<2*(b^2-9) := by
    apply (div_lt_iff₀ (mul_pos (pow_pos hn _) hph)).mpr
    have hh := (div_lt_iff₀ (pow_pos hn N)).mp hs
    nlinarith only [mul_lt_mul_of_pos_left hh (by norm_num : (0:ℝ)<27),
      mul_lt_mul_of_pos_left hc (pow_pos hn N)]
  rw [gsr_scale_factorization hb0 N hN he]
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hrat)

end RWZ
