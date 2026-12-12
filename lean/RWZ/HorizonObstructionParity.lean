import RWZ.HorizonObstructionParityTransfer
import RWZ.HorizonObstructionParityAS

namespace RWZ.HorizonObstructionParity

/-- ALL polar local horizon obstructions are nonzero,including AS.
No singular exceptional-frequency division is used. -/
theorem actual_polar_source_all_nonzero (ell : ℕ) (hell : 2≤ell) (N : ℕ) (hN : 0<N) :
    horizonModeCoefficient .polar ell N≠0 := by
  by_cases he : N=removableASIndex ell
  · subst N
    exact actual_polar_AS_nonzero ell hell
  · exact actual_polar_nonAS_nonzero ell hell N hN he

theorem actual_polar_Frobenius_all_nonzero (ell : ℕ) (hell : 2≤ell) (N : ℕ) (hN : 0<N) :
    physicalFrobeniusResidue (physicalZerilliCoeff ((multipoleL ell-2)/2)) N≠0 := by
  have hn := actual_polar_source_all_nonzero ell hell N hN
  change physicalSourceResidue (physicalZerilliCoeff ((multipoleL ell-2)/2)) N≠0 at hn
  intro hz
  apply hn
  simp only [physicalSourceResidue,hz,mul_zero]

/-- Exact actual local RW/Z zero-set dictionary on the whole positive
integer lattice. This is not a full Green denominator classification. -/
theorem actual_both_parities_zero_iff (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (N : ℕ) (hN : 0<N) :
    horizonModeCoefficient p ell N=0 ↔ p=Parity.axial ∧ N=removableASIndex ell := by
  cases p with
  | axial =>
    change physicalSourceResidue (physicalRWCoeff (multipoleL ell)) N=0 ↔ Parity.axial=Parity.axial ∧ _
    simp only [true_and]
    exact HorizonObstructionLeaver.actual_integer_ell_source_zero_iff ell hell N hN
  | polar =>
    simp only [Parity.noConfusion,reduceCtorEq,false_and,iff_false]
    exact actual_polar_source_all_nonzero ell hell N hN

/-- Cross-multiplied source formula remains correct at AS; no division. -/
theorem actual_index_transfer (ell : ℕ) (hell : 2≤ell) (N : ℕ) (hN : 0<N) :
    ((removableASIndex ell:ℂ)-(N:ℂ))*horizonModeCoefficient .polar ell N=
      ((removableASIndex ell:ℂ)+(N:ℂ))*horizonModeCoefficient .axial ell N := by
  have h := actual_source_residue_transfer ell hell N hN
  have hf : (removableASIndex ell:ℂ)=2*(darbouxGamma (multipoleL ell):ℂ) := by
    exact_mod_cast removable_as_index_frequency ell
  rw [hf]
  linear_combination 2*h

theorem actual_nonAS_ratio (ell : ℕ) (hell : 2≤ell) (N : ℕ) (hN : 0<N)
    (hne : N≠removableASIndex ell) :
    horizonModeCoefficient .polar ell N=
      (((removableASIndex ell:ℂ)+(N:ℂ))/((removableASIndex ell:ℂ)-(N:ℂ)))*
        horizonModeCoefficient .axial ell N := by
  have hd : (removableASIndex ell:ℂ)-(N:ℂ)≠0 := by
    intro he
    exact hne ((Nat.cast_inj (R:=ℂ)).mp (sub_eq_zero.mp he).symm)
  have h := actual_index_transfer ell hell N hN
  field_simp (disch := simp [hd]) [hd]
  linear_combination h

end RWZ.HorizonObstructionParity
