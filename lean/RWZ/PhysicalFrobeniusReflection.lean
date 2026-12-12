import RWZ.PhysicalFrobeniusSource

namespace RWZ
open PowerSeries Finset Complex Filter
open scoped Topology

theorem physical_euler_mul (A B : PowerSeries ℂ) :
    physicalEuler (A*B) = physicalEuler A*B+A*physicalEuler B := by
  unfold physicalEuler
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

theorem physical_euler_X_pow (N : ℕ) :
    physicalEuler (X^N) = C ℂ (N:ℂ)*X^N := by
  ext m
  rw [physical_euler_coeff,coeff_C_mul]
  by_cases hm : m = N
  · subst m
    rfl
  · simp [coeff_X_pow,hm,Ne.symm hm]

/-- Exact reflection of the reduced physical equation at a resonance. -/
theorem physical_frobenius_reflection_operator (w : ℕ → ℂ) (N : ℕ) (B : PowerSeries ℂ) :
    physicalFrobeniusOperator w (-(N:ℂ)/2) (X^N*B) =
      X^N*physicalFrobeniusOperator w ((N:ℂ)/2) B := by
  unfold physicalFrobeniusOperator
  simp only [physical_euler_mul,physical_euler_X_pow]
  have hC : physicalEuler (C ℂ (N:ℂ)) = 0 := by simp [physicalEuler]
  have hAdd (A B : PowerSeries ℂ) : physicalEuler (A+B) = physicalEuler A+physicalEuler B := by
    simp [physicalEuler,mul_add]
  rw [hAdd,physical_euler_mul,physical_euler_mul,hC,zero_mul,zero_add,
    physical_euler_mul,physical_euler_X_pow]
  rw [show 2*(-(N:ℂ)/2) = -(N:ℂ) by ring,
    show 2*((N:ℂ)/2) = (N:ℂ) by ring]
  simp only [map_neg,map_natCast]
  ring

noncomputable def physicalReflectedResidueSeries (w : ℕ → ℂ) (N : ℕ) : PowerSeries ℂ :=
  C ℂ (physicalFrobeniusResidue w N)*X^N*physicalFrobeniusSeries w ((N:ℂ)/2)

theorem physical_reflected_positive_regular (N m : ℕ) (hN : 0 < N) (hm : 0 < m) :
    (m:ℂ)+2*((N:ℂ)/2) ≠ 0 := by
  have he : (m:ℂ)+2*((N:ℂ)/2) = ((m+N:ℕ):ℂ) := by push_cast; ring
  rw [he]
  exact_mod_cast (show m+N ≠ 0 by omega)

/-- The reflected positive formal solution solves the resonant equation.
This is an exact operator identity for the actual potential coefficients. -/
theorem physical_reflected_residue_equation (w : ℕ → ℂ) (N : ℕ) (hw : w 0 = 0)
    (hN : 0 < N) :
    physicalFrobeniusOperator w (-(N:ℂ)/2) (physicalReflectedResidueSeries w N) = 0 := by
  have hlin (c : ℂ) (s : ℂ) (B : PowerSeries ℂ) :
      physicalFrobeniusOperator w s (C ℂ c*B) = C ℂ c*physicalFrobeniusOperator w s B := by
    have hc : physicalEuler (C ℂ c) = 0 := by simp [physicalEuler]
    unfold physicalFrobeniusOperator
    simp only [physical_euler_mul,hc,zero_mul,zero_add]
    ring
  rw [physicalReflectedResidueSeries,mul_assoc,hlin,physical_frobenius_reflection_operator,
    physical_frobenius_formal_solution w _ hw
      (fun m hm => physical_reflected_positive_regular N m hN hm),mul_zero,mul_zero]

theorem physical_reflected_residue_coeff (w : ℕ → ℂ) (N m : ℕ) :
    coeff ℂ m (physicalReflectedResidueSeries w N) =
      if N ≤ m then physicalFrobeniusResidue w N*physicalFrobeniusCoeff w ((N:ℂ)/2) (m-N) else 0 := by
  rw [physicalReflectedResidueSeries,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
  split_ifs <;> simp [physicalFrobeniusSeries]

theorem physical_reflected_residue_unit (w : ℕ → ℂ) (N : ℕ) :
    coeff ℂ N (physicalReflectedResidueSeries w N) = physicalFrobeniusResidue w N := by
  simp [physical_reflected_residue_coeff,physical_frobenius_unit]

theorem physical_reflected_residue_prefix (w : ℕ → ℂ) (N m : ℕ) (hm : m < N) :
    coeff ℂ m (physicalReflectedResidueSeries w N) = 0 := by
  simp [physical_reflected_residue_coeff,not_le.mpr hm]

theorem physical_reflected_residue_recurrence (w : ℕ → ℂ) (N m : ℕ)
    (hw : w 0 = 0) (hN : 0 < N) (hm : 0 < m) :
    (m:ℂ)*((m:ℂ)-(N:ℂ))*coeff ℂ m (physicalReflectedResidueSeries w N) =
      ∑ l ∈ Ico 1 m, w (m-l)*coeff ℂ l (physicalReflectedResidueSeries w N) := by
  let B := physicalReflectedResidueSeries w N
  have h0 : coeff ℂ 0 B = 0 := physical_reflected_residue_prefix w N 0 hN
  have hc : coeff ℂ m (mk w*B) = ∑ l ∈ Ico 1 m, w (m-l)*coeff ℂ l B := by
    rw [mul_comm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_mk]
    rw [sum_range_succ]
    simp only [Nat.sub_self,hw,mul_zero,add_zero]
    rw [←sum_range_add_sum_Ico _ (show 1 ≤ m from hm)]
    simp only [sum_range_one,Nat.sub_zero,h0,zero_mul,zero_add]
    apply sum_congr rfl
    intro l hl
    ring
  have he := congrArg (coeff ℂ m) (physical_reflected_residue_equation w N hw hN)
  change coeff ℂ m (physicalFrobeniusOperator w (-(N:ℂ)/2) B) = _ at he
  rw [physicalFrobeniusOperator,map_sub,map_add,coeff_C_mul,
    physical_euler_coeff,physical_euler_coeff,hc,map_zero] at he
  linear_combination he

end RWZ
