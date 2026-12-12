import RWZ.HorizonObstructionLeaverRecurrence
import RWZ.PhysicalFrobeniusOperator

namespace RWZ.HorizonObstructionLeaver
open PowerSeries

/-- The exact transformed differential operator on formal series, expanded
only to make its three-term coefficient formula explicit. -/
noncomputable def seriesOperator (L : ℝ) (N : ℕ) (A : PowerSeries ℂ) : PowerSeries ℂ :=
  physicalEuler (derivative ℂ A)-C ℂ 2*(X*physicalEuler (derivative ℂ A))+
    X^2*physicalEuler (derivative ℂ A)+C ℂ (1-(N:ℂ))*derivative ℂ A+
    C ℂ (4*(N:ℂ)-4)*physicalEuler A+C ℂ (3-2*(N:ℂ))*(X*physicalEuler A)+
    C ℂ (-2*(N:ℂ)^2+2*(N:ℂ)-(L:ℂ)+3)*A+
    C ℂ ((N:ℂ)^2-2*(N:ℂ)-3)*(X*A)

private theorem coeff_Xsq_euler_derivative (A : PowerSeries ℂ) (n : ℕ) :
    coeff ℂ (n+1) (X^2*physicalEuler (derivative ℂ A))=
      (n:ℂ)*((n:ℂ)-1)*coeff ℂ n A := by
  cases n with
  | zero => simp [pow_two,mul_assoc,physicalEuler]
  | succ n =>
    rw [show n+1+1=n+2 by omega,coeff_X_pow_mul,physical_euler_coeff,coeff_derivative]
    push_cast
    ring

theorem operator_coeff_succ (L : ℝ) (N n : ℕ) (A : PowerSeries ℂ) :
    coeff ℂ (n+1) (seriesOperator L N A)=
      (alpha N (n+1):ℂ)*coeff ℂ (n+2) A-
        ((L+diagonal N (n+1):ℝ):ℂ)*coeff ℂ (n+1) A+
        (gamma N (n+1):ℂ)*coeff ℂ n A := by
  simp only [seriesOperator,(coeff ℂ (n+1)).map_sub,(coeff ℂ (n+1)).map_add,coeff_C_mul,
    coeff_succ_X_mul,coeff_Xsq_euler_derivative,physical_euler_coeff,coeff_derivative]
  simp only [alpha,diagonal,gamma]
  push_cast
  ring

theorem operator_coeff_zero (L : ℝ) (N : ℕ) (A : PowerSeries ℂ) :
    coeff ℂ 0 (seriesOperator L N A)=
      (alpha N 0:ℂ)*coeff ℂ 1 A-((L+diagonal N 0:ℝ):ℂ)*coeff ℂ 0 A := by
  simp only [seriesOperator,(coeff ℂ 0).map_sub,(coeff ℂ 0).map_add,coeff_C_mul,
    physical_euler_coeff,coeff_derivative]
  simp only [pow_two,mul_assoc,coeff_zero_X_mul,alpha,diagonal]
  simp only [Nat.cast_zero,zero_mul,add_zero,zero_add,sub_zero,mul_zero,sub_self]
  push_cast
  ring

noncomputable def prefixProduct (N : ℕ) : ℕ → ℝ
  | 0 => 1
  | m+1 => prefixProduct N m*alpha N m

theorem prefixProduct_resonance (N : ℕ) (hN : 0<N) : prefixProduct N N=0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [prefixProduct]
  simp [alpha]

end RWZ.HorizonObstructionLeaver
