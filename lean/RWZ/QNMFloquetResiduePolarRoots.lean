import RWZ.QNMFloquetResiduePhysical
import RWZ.QNMParityTransferRoots

/-! Actual selected POLAR roots, both banks. No arbitrary kappa zero is
accepted as a physical QNM. All final pole guards are derived internally. -/
namespace RWZ.QNMFloquetResiduePolar
open Complex Set Filter ExteriorJost PhysicalQNM PhysicalQNMZeros
open scoped Topology ComplexConjugate

/-- Consume the actual Z root and simple-derivative facts, not an assumed
isospectrality or desired monodromy identity. -/
theorem of_polar_root_facts (ell : ℕ) (hell : 2≤ell) (n : ℕ)
    (hz : QNMParityTransfer.ZRootFacts ell hell n) (h : ℝ) (hh : 0<h) :
    QNMFloquetResiduePhysical.RootDictionary .polar ell hell 1 h (sPole ell hell n) :=
  QNMFloquetResiduePhysical.actual_simple_root_dictionary .polar ell hell (Or.inl rfl)
    hz.plus_bank h hh hz.incidence_zero hz.incidence_simple

/-- Exact actual bank parity also transfers a physical opposite-root
witness. The helper takes an actual axial dictionary, never kappa=0 alone. -/
theorem transfer_axial_dictionary (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ=-1) {z : ℂ} (h : ℝ) (hh : 0<h)
    (hd : QNMFloquetResiduePhysical.RootDictionary .axial ell hell σ h z) :
    QNMFloquetResiduePhysical.RootDictionary .polar ell hell σ h z := by
  have hz : PhysicalIncidence.Ainc .polar ell hell σ z=0 :=
    (QNMParityTransfer.incidence_parity ell hell hσ hd.actual_bank).trans hd.actual_incidence_zero
  have hs : deriv (PhysicalIncidence.Ainc .polar ell hell σ) z≠0 := by
    rw [QNMParityTransfer.incidence_derivative_parity ell hell hσ hd.actual_bank]
    exact hd.actual_incidence_simple
  exact QNMFloquetResiduePhysical.actual_simple_root_dictionary .polar ell hell hσ
    hd.actual_bank h hh hz hs

theorem selected_plus_dictionary (ell : ℕ) (hell : 2≤ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) (h : ℝ) (hh : 0<h) :
    QNMFloquetResiduePhysical.RootDictionary .polar ell hell 1 h (sPole ell hell n) :=
  of_polar_root_facts ell hell n (QNMParityTransfer.selected_z_root_facts ell hell n hf) h hh

theorem selected_minus_dictionary (ell : ℕ) (hell : 2≤ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) (h : ℝ) (hh : 0<h) :
    QNMFloquetResiduePhysical.RootDictionary .polar ell hell (-1) h (conj (sPole ell hell n)) :=
  transfer_axial_dictionary ell hell (Or.inr rfl) h hh
    (QNMFloquetResiduePhysical.selected_minus_dictionary ell hell n hf h hh)

/-- Actual selected polar suffix, all finite source/observer positions.
The caller supplies only ell>=2 and fixed h>0. Actual physical zeros and
simplicity, both bank choices and nonzero kappa' are conclusions. -/
theorem actual_selected_both_banks (ell : ℕ) (hell : 2≤ell) (h : ℝ) (hh : 0<h) :
    ∃N0 : ℕ,∀n : ℕ,N0≤n →
      QNMFloquetResiduePhysical.RootDictionary .polar ell hell 1 h (sPole ell hell n) ∧
      QNMFloquetResiduePhysical.RootDictionary .polar ell hell (-1) h (conj (sPole ell hell n)) := by
  obtain ⟨N0,C,_hC,hroots⟩ := actual_physical_qnm_zeros ell hell
  exact ⟨N0,fun n hn => ⟨selected_plus_dictionary ell hell n (hroots n hn) h hh,
    selected_minus_dictionary ell hell n (hroots n hn) h hh⟩⟩

end RWZ.QNMFloquetResiduePolar
