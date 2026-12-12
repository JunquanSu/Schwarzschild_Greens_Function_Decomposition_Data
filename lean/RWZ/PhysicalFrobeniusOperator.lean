import RWZ.PhysicalFrobeniusRecurrence

namespace RWZ
open PowerSeries Finset

/-- z d/dz, exactly the X derivative when z=-exp X. -/
noncomputable def physicalEuler (B : PowerSeries ℂ) : PowerSeries ℂ :=
  X*derivative ℂ B

theorem physical_euler_coeff (B : PowerSeries ℂ) (m : ℕ) :
    coeff ℂ m (physicalEuler B) = (m:ℂ)*coeff ℂ m B := by
  cases m with
  | zero => simp [physicalEuler, coeff_zero_X_mul]
  | succ n =>
    rw [physicalEuler, show coeff ℂ (n+1) (X*derivative ℂ B) =
      coeff ℂ n (derivative ℂ B) by simpa using coeff_X_pow_mul (derivative ℂ B) 1 n,
      coeff_derivative]
    push_cast
    ring

/-- The physical reduced equation is (theta^2+2s theta-W)B=0. -/
noncomputable def physicalFrobeniusOperator (w : ℕ → ℂ) (s : ℂ)
    (B : PowerSeries ℂ) : PowerSeries ℂ :=
  physicalEuler (physicalEuler B)+C ℂ (2*s)*physicalEuler B-mk w*B

theorem physical_convolution_coeff (w : ℕ → ℂ) (B : PowerSeries ℂ) (hw : w 0 = 0)
    (hB : coeff ℂ 0 B = 1) {m : ℕ} (hm : 0 < m) :
    coeff ℂ m (mk w*B) = w m+∑ l ∈ Ico 1 m, w (m-l)*coeff ℂ l B := by
  rw [mul_comm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk]
  rw [sum_range_succ]
  simp only [Nat.sub_self,hw,mul_zero,add_zero]
  rw [←sum_range_add_sum_Ico _ (show 1 ≤ m from hm)]
  simp only [sum_range_one,Nat.sub_zero,hB,one_mul]
  congr 1
  apply sum_congr rfl
  intro l hl
  ring

/-- Exact coefficient extraction from the physical differential operator. -/
theorem physical_operator_coeff (w : ℕ → ℂ) (s : ℂ) (B : PowerSeries ℂ)
    (hw : w 0 = 0) (hB : coeff ℂ 0 B = 1) {m : ℕ} (hm : 0 < m) :
    coeff ℂ m (physicalFrobeniusOperator w s B) =
      (m:ℂ)*((m:ℂ)+2*s)*coeff ℂ m B-
        (w m+∑ l ∈ Ico 1 m, w (m-l)*coeff ℂ l B) := by
  rw [physicalFrobeniusOperator,map_sub,map_add,coeff_C_mul,
    physical_euler_coeff,physical_euler_coeff,
    physical_convolution_coeff w B hw hB hm]
  ring

noncomputable def physicalFrobeniusSeries (w : ℕ → ℂ) (s : ℂ) : PowerSeries ℂ :=
  mk (physicalFrobeniusCoeff w s)

/-- The constructed series solves the exact formal physical equation at
every nonresonant parameter; actual analytic convergence remains separate. -/
theorem physical_frobenius_formal_solution (w : ℕ → ℂ) (s : ℂ) (hw : w 0 = 0)
    (hs : ∀ m : ℕ, 0 < m → (m:ℂ)+2*s ≠ 0) :
    physicalFrobeniusOperator w s (physicalFrobeniusSeries w s) = 0 := by
  ext m
  cases m with
  | zero =>
    simp [physicalFrobeniusOperator,physical_euler_coeff,coeff_zero_eq_constantCoeff,
      physicalFrobeniusSeries,hw,physicalEuler]
  | succ n =>
    rw [physical_operator_coeff w s _ hw
      (by simp [physicalFrobeniusSeries,physical_frobenius_unit]) (by omega)]
    simp only [physicalFrobeniusSeries,coeff_mk,map_zero]
    rw [physical_frobenius_recurrence w s (by omega) (hs (n+1) (by omega)),sub_self]

theorem physical_rw_formal_solution (L : ℝ) (s : ℂ)
    (hs : ∀ m : ℕ, 0 < m → (m:ℂ)+2*s ≠ 0) :
    physicalFrobeniusOperator (physicalRWCoeff L) s
      (physicalFrobeniusSeries (physicalRWCoeff L) s) = 0 :=
  physical_frobenius_formal_solution _ s (physical_rw_coeff_zero L) hs

theorem physical_zerilli_formal_solution (lam : ℝ) (s : ℂ)
    (hs : ∀ m : ℕ, 0 < m → (m:ℂ)+2*s ≠ 0) :
    physicalFrobeniusOperator (physicalZerilliCoeff lam) s
      (physicalFrobeniusSeries (physicalZerilliCoeff lam) s) = 0 :=
  physical_frobenius_formal_solution _ s (physical_zerilli_coeff_zero lam) hs

end RWZ
