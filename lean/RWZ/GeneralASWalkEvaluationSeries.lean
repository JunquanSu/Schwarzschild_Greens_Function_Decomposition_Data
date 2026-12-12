import RWZ.GeneralASHorizonComparison
import Mathlib.RingTheory.PowerSeries.WellKnown

namespace RWZ
open Finset

noncomputable def waeR : PowerSeries ℚ := PowerSeries.mk (fun _ => 1)
noncomputable def waeE (N : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun j => (N:ℚ)^j/(j.factorial:ℚ))
noncomputable def waeEval (P : Polynomial ℚ) : PowerSeries ℚ := P.aeval waeR

@[simp] theorem wae_r_coeff (j : ℕ) : PowerSeries.coeff ℚ j waeR=1 := by
  simp [waeR]

theorem wae_r_inverse : waeR*(1-PowerSeries.X)=1 :=
  PowerSeries.mk_one_mul_one_sub_eq_one ℚ

theorem wae_r_derivative : PowerSeries.derivative ℚ waeR=waeR^2 := by
  ext j
  simp [PowerSeries.coeff_derivative,pow_two,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem wae_e_derivative (N : ℕ) :
    PowerSeries.derivative ℚ (waeE N)=PowerSeries.C ℚ (N:ℚ)*waeE N := by
  ext j
  simp only [PowerSeries.coeff_derivative,waeE,PowerSeries.coeff_mk,
    PowerSeries.coeff_C_mul,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp
  <;> ring

theorem wae_eval_derivative (P : Polynomial ℚ) :
    PowerSeries.derivative ℚ (waeEval P)=waeR^2*waeEval P.derivative := by
  rw [waeEval,Derivation.map_aeval,wae_r_derivative]
  simp only [smul_eq_mul,waeEval]
  ring

theorem wae_eval_constant (P : Polynomial ℚ) :
    PowerSeries.constantCoeff ℚ (waeEval P)=P.eval 1 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa [waeEval,map_add] using congrArg₂ (·+·) hP hQ
  | monomial n a => simp [waeEval,Polynomial.aeval_monomial,waeR]

theorem wae_eval_step (n : ℕ) (P : Polynomial ℚ) :
    (1-PowerSeries.X)*waeEval (chExactStep n P)=
      PowerSeries.C ℚ (n:ℚ)*waeEval P+PowerSeries.derivative ℚ (waeEval P) := by
  have hr : (1-PowerSeries.X)*waeR=1 := by rw [mul_comm]; exact wae_r_inverse
  rw [wae_eval_derivative]
  dsimp [waeEval,chExactStep]
  simp only [map_add,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,map_natCast]
  calc
    _ = ((1-PowerSeries.X)*waeR)*
        ((n:PowerSeries ℚ)*Polynomial.aeval waeR P+
          waeR^2*Polynomial.aeval waeR P.derivative) := by ring
    _ = _ := by rw [hr,one_mul]

end RWZ
