import RWZ.SpecialFrequencyRemovable
import RWZ.PhysicalFrobeniusAllResidues

namespace RWZ
open Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000

noncomputable def selectionCoefficientGerm (w : ℕ → ℂ) (N m : ℕ) : ℂ → ℂ :=
  removableGerm (fun s => physicalFrobeniusCoeff w s m) (-(N:ℂ)/2)

noncomputable def selectionPrefixDerivative (w : ℕ → ℂ) (N m : ℕ) : ℂ :=
  deriv (fun s => physicalFrobeniusCoeff w s m) (-(N:ℂ)/2)

theorem selection_coefficient_quotient (w : ℕ → ℂ) (s : ℂ) (m : ℕ) (hm : 0 < m) :
    physicalFrobeniusCoeff w s m = physicalFrobeniusNumerator w m s /
      ((m:ℂ)*((m:ℂ)+2*s)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact physical_frobenius_step w s n

theorem selection_numerator_zero (w : ℕ → ℂ) (N : ℕ) (hN : 0 < N)
    (hz : physicalFrobeniusResidue w N = 0) :
    physicalFrobeniusNumerator w N (-(N:ℂ)/2) = 0 := by
  have hn : (2*(N:ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hN.ne')
  change physicalFrobeniusNumerator w N (-(N:ℂ)/2)/(2*(N:ℂ)) = 0 at hz
  exact (div_eq_zero_iff.mp hz).resolve_right hn

theorem selection_numerator_derivative (w : ℕ → ℂ) (N : ℕ) :
    HasDerivAt (physicalFrobeniusNumerator w N)
      (∑ j ∈ Ico 1 N, w (N-j)*selectionPrefixDerivative w N j) (-(N:ℂ)/2) := by
  have hs : HasDerivAt (fun s => ∑ j ∈ Ico 1 N,
      w (N-j)*physicalFrobeniusCoeff w s j)
      (∑ j ∈ Ico 1 N, w (N-j)*selectionPrefixDerivative w N j) (-(N:ℂ)/2) := by
    apply HasDerivAt.sum
    intro j hj
    exact ((physical_frobenius_prefix_analytic w N j (mem_Ico.mp hj).2).differentiableAt.hasDerivAt).const_mul _
  exact hs.const_add (w N)

theorem selection_prefix_derivative_zero (w : ℕ → ℂ) (N : ℕ) :
    selectionPrefixDerivative w N 0 = 0 := by
  simp [selectionPrefixDerivative, physical_frobenius_unit]

theorem selection_prefix_derivative_step (w : ℕ → ℂ) (N m : ℕ)
    (hm : 0 < m) (hmN : m < N) :
    selectionPrefixDerivative w N m =
      ((∑ j ∈ Ico 1 m, w (m-j)*selectionPrefixDerivative w N j) -
        2*(m:ℂ)*physicalFrobeniusCoeff w (-(N:ℂ)/2) m) /
        ((m:ℂ)*((m:ℂ)-(N:ℂ))) := by
  have hmc : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmn : (m:ℂ)-(N:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hmN.ne)
  have hd : (m:ℂ)*((m:ℂ)+2*(-(N:ℂ)/2)) ≠ 0 := by
    convert mul_ne_zero hmc hmn using 1 <;> ring
  have hnum : HasDerivAt (physicalFrobeniusNumerator w m)
      (∑ j ∈ Ico 1 m, w (m-j)*selectionPrefixDerivative w N j) (-(N:ℂ)/2) := by
    have hs : HasDerivAt (fun s => ∑ j ∈ Ico 1 m,
        w (m-j)*physicalFrobeniusCoeff w s j)
        (∑ j ∈ Ico 1 m, w (m-j)*selectionPrefixDerivative w N j) (-(N:ℂ)/2) := by
      apply HasDerivAt.sum
      intro j hj
      exact ((physical_frobenius_prefix_analytic w N j
        (lt_trans (mem_Ico.mp hj).2 hmN)).differentiableAt.hasDerivAt).const_mul _
    exact hs.const_add (w m)
  have hden : HasDerivAt (fun s : ℂ => (m:ℂ)*((m:ℂ)+2*s)) (2*(m:ℂ)) (-(N:ℂ)/2) := by
    convert (((hasDerivAt_id (-(N:ℂ)/2)).const_mul 2).const_add (m:ℂ)).const_mul (m:ℂ) using 1 <;> ring
  have hq := (hnum.div hden hd).deriv
  have heq : (fun s : ℂ => physicalFrobeniusNumerator w m s/((m:ℂ)*((m:ℂ)+2*s))) =
      fun s => physicalFrobeniusCoeff w s m := by
    funext s
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    exact (physical_frobenius_step w s n).symm
  rw [heq] at hq
  have ha := physical_frobenius_recurrence w (-(N:ℂ)/2) hm
    (show (m:ℂ)+2*(-(N:ℂ)/2) ≠ 0 by convert hmn using 1 <;> ring)
  change (m:ℂ)*((m:ℂ)+2*(-(N:ℂ)/2))*physicalFrobeniusCoeff w (-(N:ℂ)/2) m =
    physicalFrobeniusNumerator w m (-(N:ℂ)/2) at ha
  have hp : (m:ℂ)+2*(-(N:ℂ)/2) = (m:ℂ)-(N:ℂ) := by ring
  rw [hp] at hq ha
  change deriv (fun s => physicalFrobeniusCoeff w s m) (-(N:ℂ)/2) = _
  rw [hq, ←ha]
  field_simp [hmc,hmn]
  <;> ring

theorem selection_resonant_regularized_identity (w : ℕ → ℂ) (N : ℕ) (hN : 0 < N)
    (hz : physicalFrobeniusResidue w N = 0) :
    (fun s : ℂ => (s-(-(N:ℂ)/2))*physicalFrobeniusCoeff w s N) =
      fun s => physicalFrobeniusNumerator w N s/(2*(N:ℂ)) := by
  funext s
  by_cases hs : s = -(N:ℂ)/2
  · subst s
    simp [selection_numerator_zero w N hN hz]
  · have hn : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hd : (N:ℂ)+2*s ≠ 0 := by
      intro h
      apply hs
      linear_combination h/2
    rw [selection_coefficient_quotient w s N hN]
    rw [show s-(-(N:ℂ)/2) = ((N:ℂ)+2*s)/2 by ring]
    field_simp [hn,hd]
    <;> ring

/-- The actual finite resonant coefficient, not the raw division-by-zero value. -/
theorem selection_resonant_finite_value (w : ℕ → ℂ) (N : ℕ) (hN : 0 < N)
    (hz : physicalFrobeniusResidue w N = 0) :
    selectionCoefficientGerm w N N (-(N:ℂ)/2) =
      deriv (physicalFrobeniusNumerator w N) (-(N:ℂ)/2)/(2*(N:ℂ)) := by
  rw [selectionCoefficientGerm, removable_germ_finite_value,
    selection_resonant_regularized_identity w N hN hz, deriv_div_const]

theorem selection_resonant_finite_prefix_formula (w : ℕ → ℂ) (N : ℕ) (hN : 0 < N)
    (hz : physicalFrobeniusResidue w N = 0) :
    selectionCoefficientGerm w N N (-(N:ℂ)/2) =
      (∑ j ∈ Ico 1 N, w (N-j)*selectionPrefixDerivative w N j)/(2*(N:ℂ)) := by
  rw [selection_resonant_finite_value w N hN hz, (selection_numerator_derivative w N).deriv]

theorem selection_resonant_raw_assigned (w : ℕ → ℂ) (N : ℕ) (hN : 0 < N) :
    physicalFrobeniusCoeff w (-(N:ℂ)/2) N = 0 := by
  rw [selection_coefficient_quotient w _ N hN,
    show (N:ℂ)*((N:ℂ)+2*(-(N:ℂ)/2)) = 0 by ring, div_zero]

end RWZ
