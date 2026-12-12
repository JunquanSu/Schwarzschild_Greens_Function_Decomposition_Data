import RWZ.QNMResidueAllPositions

namespace RWZ.QNMResidueAllPositions
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology ComplexConjugate

/-- Nonvacuous actual ell2, negative and crossed observers; no radial premise. -/
theorem control_actual_negative : ∃N0 : ℕ,∃C : ℝ,0<C ∧ ∀n : ℕ,N0≤n →
    ‖normalizedResidue 2 (by decide) n (-1) (-2)-
      1/(3*(Real.pi:ℂ)*PhysicalIncidenceN1.mu (PhysicalQNM.center n)*(realCenter n:ℂ))‖≤
      C/(realCenter n*sqrt (realCenter n)) :=
  actual_negative_residue_rate 2 (by decide) (by norm_num) (by norm_num)

theorem control_actual_cross : ∃N0 : ℕ,∃C : ℝ,0<C ∧ ∀n : ℕ,N0≤n →
    ‖normalizedResidue 2 (by decide) n (-1) 2-(-Complex.I/(6*(Real.pi:ℂ)*(realCenter n:ℂ)))‖≤
      C/(realCenter n*sqrt (realCenter n)) :=
  actual_cross_residue_rate 2 (by decide) (by norm_num) (by norm_num)

/-- Known source+1 coefficient before any asymptotic approximation. -/
theorem control_source_sign :
    ((2*Complex.I)*(2*Complex.I))/(-2*(-1:ℂ)*(2*Complex.I)*(4*Complex.I))=1/4 := by
  field_simp [Complex.I_ne_zero]
  ring_nf

theorem control_wrong_source_sign :
    ((2*Complex.I)*(2*Complex.I))/(2*(-1:ℂ)*(2*Complex.I)*(4*Complex.I))≠1/4 := by
  have he : ((2*Complex.I)*(2*Complex.I))/(2*(-1:ℂ)*(2*Complex.I)*(4*Complex.I))= -(1/4:ℂ) := by
    field_simp [Complex.I_ne_zero]
    ring_nf
  rw [he]
  norm_num

theorem control_wrong_missing_B :
    ((2*Complex.I)*(2*Complex.I))/(-2*(-1:ℂ)*(4*Complex.I))≠1/4 := by
  have he : ((2*Complex.I)*(2*Complex.I))/(-2*(-1:ℂ)*(4*Complex.I))=Complex.I/2 := by
    field_simp [Complex.I_ne_zero]
    ring_nf
  rw [he]
  intro h
  have hi := congrArg Complex.im h
  norm_num at hi

theorem control_frequency_and_clockwise (r : ℂ) : (-Complex.I)*(Complex.I*r)=r := by
  calc
    _ = (-Complex.I*Complex.I)*r := by ring
    _ = r := by simp

theorem control_wrong_clockwise : (-Complex.I)*(Complex.I*(1:ℂ))≠-(1:ℂ) := by
  rw [control_frequency_and_clockwise]
  norm_num

/-- Exact all-index relative coefficient: negative-negative is 4/3 of
positive-positive, and not their mistaken identical leading normalization. -/
theorem control_negative_geometry_ratio (n : ℕ) :
    leading n (-1) (-2)=(4/3:ℂ)*leading n 1 2 := by
  rw [leading_negative n (by norm_num) (by norm_num),leading_positive n (by norm_num) (by norm_num)]
  ring

theorem control_cross_orientation (n : ℕ) :
    leading n (-1) 2=leading n 2 (-1) ∧
      leading n (-1) 2= -Complex.I/(6*(Real.pi:ℂ)*(realCenter n:ℂ)) := by
  exact ⟨leading_reciprocal n _ _,leading_cross n (by norm_num) (by norm_num)⟩

theorem control_paired_imaginary_may_cancel : Complex.I≠0 ∧ Complex.I+conj Complex.I=0 := by simp

end RWZ.QNMResidueAllPositions
