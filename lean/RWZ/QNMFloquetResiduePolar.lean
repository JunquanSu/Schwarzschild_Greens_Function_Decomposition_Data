import RWZ.QNMFloquetResiduePolarRoots
import RWZ.QNMParityTransferResidue

namespace RWZ.QNMFloquetResiduePolar
open Complex Set Filter ExteriorJost PhysicalQNM PhysicalQNMZeros
open scoped Topology ComplexConjugate

/-- Equality with the older actual source-normalized polar residue is
proved by uniqueness of the actual Green quotient limit, including X=Y. -/
theorem selected_source_residue_dictionary (ell : ℕ) (hell : 2≤ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) (h : ℝ) (hh : 0<h) (X Y : ℝ) :
    QNMFloquetResiduePhysical.residue .polar ell 1 h (sPole ell hell n) X Y=
      QNMParityTransfer.zResidue ell hell n X Y := by
  exact tendsto_nhds_unique ((selected_plus_dictionary ell hell n hf h hh).s_residue X Y)
    (QNMParityTransfer.selected_z_s_residue ell hell n hf X Y)

/-- Complete exact polar dictionary with no supplied physical pole facts.
This is not a first-correction or an arbitrary-monodromy-zero theorem. -/
theorem actual_selected_source_dictionary (ell : ℕ) (hell : 2≤ell) (h : ℝ) (hh : 0<h) :
    ∃N0 : ℕ,∀n : ℕ,N0≤n →
      QNMFloquetResiduePhysical.RootDictionary .polar ell hell 1 h (sPole ell hell n) ∧
      QNMFloquetResiduePhysical.RootDictionary .polar ell hell (-1) h (conj (sPole ell hell n)) ∧
      ∀X Y : ℝ,QNMFloquetResiduePhysical.residue .polar ell 1 h (sPole ell hell n) X Y=
        QNMParityTransfer.zResidue ell hell n X Y := by
  obtain ⟨N0,C,_hC,hroots⟩ := actual_physical_qnm_zeros ell hell
  exact ⟨N0,fun n hn => ⟨selected_plus_dictionary ell hell n (hroots n hn) h hh,
    selected_minus_dictionary ell hell n (hroots n hn) h hh,
    selected_source_residue_dictionary ell hell n (hroots n hn) h hh⟩⟩

end RWZ.QNMFloquetResiduePolar
