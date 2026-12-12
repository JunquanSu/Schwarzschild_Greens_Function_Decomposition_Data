import RWZ.HorizonSplitResidueUpperModes

namespace RWZ
open Set Filter MeasureTheory Finset
open scoped Topology

/-- All-N actual direct NIA residues. No NIA full-Green regularity is used. -/
noncomputable def horizonLowerModesFrequency (n : ℕ) : ℂ :=
  Complex.I*(-((n+1:ℕ):ℂ)/2)

noncomputable def horizonLowerModesResidue (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (n : ℕ) (X Y : ℝ) : ℂ :=
  limUnder (𝓝[≠] (horizonLowerModesFrequency n)) (fun k : ℂ =>
    (k-horizonLowerModesFrequency n)*horizonDirectSplitK (horizonUpperModesExpansion p ell hell) k X Y)

theorem horizon_lower_modes_residue_eq_product (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (n : ℕ) (X Y : ℝ) :
    horizonLowerModesResidue p ell hell n X Y = horizonModeResidueProduct p ell (n+1) X Y := by
  have h := (horizon_direct_nia_k_residue (horizonUpperModesExpansion p ell hell) (n+1) (by omega) X Y).limUnder_eq
  change horizonLowerModesResidue p ell hell n X Y = _ at h
  rw [horizon_upper_modes_direct_product] at h
  exact h

noncomputable def horizonLowerModesTerm (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (n : ℕ) (X Y T : ℝ) : ℂ :=
  (-Complex.I)*Complex.exp (-Complex.I*horizonLowerModesFrequency n*(T:ℂ))*
    horizonLowerModesResidue p ell hell n X Y

theorem horizon_lower_modes_term_eq_canonical (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (n : ℕ) (X Y T : ℝ) :
    horizonLowerModesTerm p ell hell n X Y T = horizonPhysicalMode p ell (n+1) X Y (-1) T := by
  have hi : -Complex.I*horizonLowerModesFrequency n = -((n+1:ℕ):ℂ)/2 := by
    unfold horizonLowerModesFrequency
    rw [←mul_assoc,show -Complex.I*Complex.I=(1:ℂ) by simp,one_mul]
  have he : Complex.exp (-Complex.I*horizonLowerModesFrequency n*(T:ℂ)) =
      (Real.exp (((n+1:ℕ):ℝ)*(-1)*T/2):ℂ) := by
    rw [hi,Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  unfold horizonLowerModesTerm
  rw [he,horizon_lower_modes_residue_eq_product]
  unfold horizonPhysicalMode
  ring

theorem horizon_lower_modes_strict (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y T : ℝ) (hT : X+Y < T) :
    Summable (fun n => ‖horizonLowerModesTerm p ell hell n X Y T‖) := by
  simpa only [horizon_lower_modes_term_eq_canonical] using horizon_physical_lower_strict p ell hell X Y T hT

theorem horizon_lower_modes_endpoint (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (X Y : ℝ) :
    (∃ l : ℂ, Tendsto (fun n => ∑ j ∈ range n, horizonLowerModesTerm p ell hell j X Y (X+Y)) atTop (𝓝 l)) ∧
    ¬Summable (fun n => ‖horizonLowerModesTerm p ell hell n X Y (X+Y)‖) := by
  simpa only [horizon_lower_modes_term_eq_canonical] using (horizon_physical_lower_endpoint p ell hell X Y).2

theorem horizon_lower_modes_exterior (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y T : ℝ) (hT : T < X+Y) :
    (¬Tendsto (fun n => horizonLowerModesTerm p ell hell n X Y T) atTop (𝓝 0)) ∧
    ¬∃ l : ℂ, Tendsto (fun n => ∑ j ∈ range n, horizonLowerModesTerm p ell hell j X Y T) atTop (𝓝 l) := by
  simpa only [horizon_lower_modes_term_eq_canonical] using horizon_physical_lower_exterior p ell hell X Y T hT

end RWZ
