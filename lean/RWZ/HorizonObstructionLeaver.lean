import RWZ.HorizonObstructionLeaverConnection
import RWZ.SpecialFrequencyRemovableEll

namespace RWZ.HorizonObstructionLeaver

/-- The actual local RW horizon obstruction can vanish only at the
algebraically special resonance. Applies to every positive integer N,
including the finite low lattice; no asymptotic or obstruction premise. -/
theorem actual_obstruction_zero_iff_AS {L : ℝ} (hL : 6≤L) (N : ℕ) (hN : 0<N) :
    physicalFrobeniusResidue (physicalRWCoeff L) N=0 ↔ (N:ℝ)=2*darbouxGamma L := by
  constructor
  · intro hz
    obtain ⟨A,hA,hE⟩ := actual_zero_residue_formal L N hN hz
    by_cases h1 : N=1
    · rw [h1] at hE
      have he := unit_solution_first_condition L A hA hE
      linarith
    · obtain ⟨n,hn⟩ : ∃n:ℕ,N=n+2 := ⟨N-2,by omega⟩
      rw [hn] at hE
      have he := unit_solution_AS_condition n L (by linarith) A hA hE
      rw [hn]
      simp only [Nat.cast_add,Nat.cast_ofNat]
      unfold darbouxGamma
      linear_combination -he/3
  · intro hfreq
    exact (miracle_actual_rw_obstruction_zero hL N hN hfreq).1

theorem actual_obstruction_ne_zero_iff_nonAS {L : ℝ} (hL : 6≤L) (N : ℕ) (hN : 0<N) :
    physicalFrobeniusResidue (physicalRWCoeff L) N≠0 ↔ (N:ℝ)≠2*darbouxGamma L :=
  not_congr (actual_obstruction_zero_iff_AS hL N hN)

/-- Exact source convention: multiplication by (-1)^N is nonzero;
classification is independent of the two local-coordinate signs. -/
theorem actual_source_obstruction_zero_iff_AS {L : ℝ} (hL : 6≤L) (N : ℕ) (hN : 0<N) :
    physicalSourceResidue (physicalRWCoeff L) N=0 ↔ (N:ℝ)=2*darbouxGamma L := by
  rw [physicalSourceResidue,mul_eq_zero]
  have hn : (-1:ℂ)^N≠0 := pow_ne_zero _ (by norm_num)
  simp only [hn,false_or]
  exact actual_obstruction_zero_iff_AS hL N hN

/-- Integer multipole dictionary, for the ACTUAL Lambert coefficient
sequence and for every positive lattice index. This is LOCAL obstruction
classification; no full Green denominator nonvanishing is asserted. -/
theorem actual_integer_ell_obstruction_zero_iff (ell : ℕ) (hell : 2≤ell)
    (N : ℕ) (hN : 0<N) :
    physicalFrobeniusResidue (physicalRWCoeff (multipoleL ell)) N=0 ↔ N=removableASIndex ell := by
  rw [actual_obstruction_zero_iff_AS (multipole_L_bound ell hell) N hN,
    ←removable_as_index_frequency ell]
  exact_mod_cast (Iff.rfl : N=removableASIndex ell ↔ N=removableASIndex ell)

theorem actual_integer_ell_obstruction_ne_zero (ell : ℕ) (hell : 2≤ell)
    (N : ℕ) (hN : 0<N) (hne : N≠removableASIndex ell) :
    physicalFrobeniusResidue (physicalRWCoeff (multipoleL ell)) N≠0 :=
  fun hz => hne ((actual_integer_ell_obstruction_zero_iff ell hell N hN).mp hz)

theorem actual_integer_ell_source_zero_iff (ell : ℕ) (hell : 2≤ell)
    (N : ℕ) (hN : 0<N) :
    physicalSourceResidue (physicalRWCoeff (multipoleL ell)) N=0 ↔ N=removableASIndex ell := by
  rw [actual_source_obstruction_zero_iff_AS (multipole_L_bound ell hell) N hN,
    ←removable_as_index_frequency ell]
  exact_mod_cast (Iff.rfl : N=removableASIndex ell ↔ N=removableASIndex ell)

end RWZ.HorizonObstructionLeaver
