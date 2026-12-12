import RWZ.GeneralASWalkEvaluation
import RWZ.OriginASResidueCoefficientTools

namespace RWZ
open PowerSeries Finset

noncomputable def gsrExp (v : ℝ) : PowerSeries ℝ := mk (fun j => v^j/(j.factorial:ℝ))
noncomputable def gsrInv : PowerSeries ℝ := mk (fun j => (-1:ℝ)^j)
def gsrJetsEq (n : ℕ) (A B : PowerSeries ℝ) : Prop := ∀ j≤n, coeff ℝ j A=coeff ℝ j B

theorem gsr_jets_refl (n : ℕ) (A : PowerSeries ℝ) : gsrJetsEq n A A := fun _ _ => rfl
theorem gsr_jets_mul {n : ℕ} {A B C D : PowerSeries ℝ}
    (hA : gsrJetsEq n A B) (hC : gsrJetsEq n C D) : gsrJetsEq n (A*C) (B*D) := by
  intro j hj
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro ab hab
  have he := mem_antidiagonal.mp hab
  rw [hA ab.1 (by omega),hC ab.2 (by omega)]

theorem gsr_jets_add {n : ℕ} {A B C D : PowerSeries ℝ}
    (hA : gsrJetsEq n A B) (hC : gsrJetsEq n C D) : gsrJetsEq n (A+C) (B+D) := by
  intro j hj
  simp only [map_add,hA j hj,hC j hj]

theorem gsr_jets_shift_constant (N : ℕ) (A : PowerSeries ℝ) :
    gsrJetsEq N (A*X^N) (C ℝ (coeff ℝ 0 A)*X^N) := by
  intro j hj
  rw [coeff_mul_X_pow',coeff_C_mul,coeff_X_pow]
  by_cases he : j=N
  · subst j
    simp
  · simp [show ¬N≤j by omega,he,Ne.symm he]

theorem gsr_jets_high_zero {N k : ℕ} (hk : N<k) : gsrJetsEq N (X^k : PowerSeries ℝ) 0 := by
  intro j hj
  simp [coeff_X_pow,show j≠k by omega,show k≠j by omega]

theorem gsr_exp_derivative (v : ℝ) : derivative ℝ (gsrExp v)=C ℝ v*gsrExp v := by
  ext j
  simp only [coeff_derivative,gsrExp,coeff_mk,coeff_C_mul,pow_succ,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  <;> ring

theorem gsr_exp_inverse (v : ℝ) : gsrExp v*gsrExp (-v)=1 := by
  apply PowerSeries.derivative.ext
  · rw [Derivation.leibniz,gsr_exp_derivative,gsr_exp_derivative]
    simp only [smul_eq_mul,map_neg,map_one]
    ring
    simp
  · simp [gsrExp,coeff_zero_eq_constantCoeff]

theorem gsr_inv_identity : (1+X)*gsrInv=(1:PowerSeries ℝ) := by
  ext j
  cases j with
  | zero => simp [gsrInv,coeff_zero_eq_constantCoeff]
  | succ j =>
    rw [add_mul,one_mul,map_add,coeff_succ_X_mul]
    simp [gsrInv,pow_succ]

theorem gsr_trunc_coeff (v : ℝ) (n j : ℕ) :
    (asExpTrunc v n).coeff j=if j≤n then (-v)^j/(j.factorial:ℝ) else 0 := by
  simp [asExpTrunc,asExpCoefficient,Polynomial.coeff_sum,Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow,Nat.lt_succ_iff]

theorem gsr_exp_trunc_jets (v : ℝ) (N : ℕ) (hN : 0<N) :
    gsrJetsEq N (gsrExp (-v))
      (((asExpTrunc v (N-1):Polynomial ℝ):PowerSeries ℝ)+C ℝ ((-v)^N/(N.factorial:ℝ))*X^N) := by
  intro j hj
  simp only [map_add,gsrExp,coeff_mk,Polynomial.coeff_coe,gsr_trunc_coeff,coeff_C_mul,coeff_X_pow]
  by_cases he : j=N
  · subst j
    simp [show ¬N≤N-1 by omega]
  · simp [show j≤N-1 by omega,he,Ne.symm he]

/-- Squaring a finite germ perturbed first at degree N. -/
theorem gsr_square_high_jets (N : ℕ) (hN : 0<N) (A : PowerSeries ℝ) (a : ℝ) :
    gsrJetsEq N ((A+C ℝ a*X^N)^2) (A^2+C ℝ (2*a*coeff ℝ 0 A)*X^N) := by
  have hs := gsr_jets_shift_constant N A
  intro j hj
  have h := hs j hj
  have hz : coeff ℝ j (X^(2*N):PowerSeries ℝ)=0 := by
    simp [coeff_X_pow,show j≠2*N by omega,show 2*N≠j by omega]
  have he : (A+C ℝ a*X^N)^2=A^2+C ℝ (2*a)*(A*X^N)+C ℝ (a^2)*X^(2*N) := by
    simp only [map_mul,map_ofNat,map_pow,pow_mul]
    ring
  rw [he]
  simp only [map_add,coeff_C_mul,hz,mul_zero,add_zero]
  rw [h,coeff_C_mul]
  ring

end RWZ
