import RWZ.HorizonSplitResidueUpperModesBasic

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1000000

noncomputable def horizonUpperModesIndex (p : Parity) (ell n : ℕ) : ℕ :=
  n+horizonUpperModesStart (physicalPotential p ell)

noncomputable def horizonUpperModesFrequency (p : Parity) (ell n : ℕ) : ℂ :=
  Complex.I*((horizonUpperModesIndex p ell n:ℂ)/2)

/-- An actual residue of the coefficient-defined reflected split, defined
from its punctured limit. Every index is in the proved physical UP domain. -/
noncomputable def horizonUpperModesResidue (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (n : ℕ) (X Y : ℝ) : ℂ :=
  limUnder (𝓝[≠] (horizonUpperModesFrequency p ell n))
    (fun k : ℂ => (k-horizonUpperModesFrequency p ell n)*
      horizonUpperReflectedSplitK (horizonUpperModesExpansion p ell hell) k X Y)

theorem horizon_upper_modes_actual_residue_limit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (n : ℕ) (X Y : ℝ) :
    Tendsto (fun k : ℂ => (k-horizonUpperModesFrequency p ell n)*
      horizonUpperReflectedSplitK (horizonUpperModesExpansion p ell hell) k X Y)
      (𝓝[≠] (horizonUpperModesFrequency p ell n))
      (𝓝 (-Complex.I*horizonDirectResidue (horizonUpperModesExpansion p ell hell)
        (horizonUpperModesIndex p ell n) X Y)) := by
  apply horizon_upper_pia_reflected_k_residue _ (horizon_upper_modes_integrable p ell hell)
  · exact horizon_upper_modes_suffix_pos (physicalPotential p ell) n
  · rw [horizon_upper_modes_potential]
    exact horizon_upper_modes_suffix_above_mass (physicalPotential p ell) n

theorem horizon_upper_modes_residue_eq_neg_product (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (n : ℕ) (X Y : ℝ) :
    horizonUpperModesResidue p ell hell n X Y =
      -horizonModeResidueProduct p ell (horizonUpperModesIndex p ell n) X Y := by
  have h := (horizon_upper_modes_actual_residue_limit p ell hell n X Y).limUnder_eq
  change horizonUpperModesResidue p ell hell n X Y = _ at h
  rw [neg_mul,horizon_upper_modes_direct_product] at h
  exact h

theorem horizon_upper_modes_residue_spec (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (n : ℕ) (X Y : ℝ) :
    Tendsto (fun k : ℂ => (k-horizonUpperModesFrequency p ell n)*
      horizonUpperReflectedSplitK (horizonUpperModesExpansion p ell hell) k X Y)
      (𝓝[≠] (horizonUpperModesFrequency p ell n)) (𝓝 (horizonUpperModesResidue p ell hell n X Y)) := by
  have h := horizon_upper_modes_actual_residue_limit p ell hell n X Y
  rw [neg_mul,horizon_upper_modes_direct_product] at h
  simpa only [horizon_upper_modes_residue_eq_neg_product] using h

noncomputable def horizonUpperModesTerm (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (n : ℕ) (X Y T : ℝ) : ℂ :=
  Complex.I*Complex.exp (-Complex.I*horizonUpperModesFrequency p ell n*(T:ℂ))*
    horizonUpperModesResidue p ell hell n X Y

theorem horizon_upper_modes_exponential (p : Parity) (ell n : ℕ) (T : ℝ) :
    Complex.exp (-Complex.I*horizonUpperModesFrequency p ell n*(T:ℂ)) =
      (Real.exp ((horizonUpperModesIndex p ell n:ℝ)*T/2):ℂ) := by
  unfold horizonUpperModesFrequency
  have hi : -Complex.I*(Complex.I*((horizonUpperModesIndex p ell n:ℂ)/2)) =
      (horizonUpperModesIndex p ell n:ℂ)/2 := by
    rw [←mul_assoc,show -Complex.I*Complex.I=(1:ℂ) by simp,one_mul]
  rw [hi,Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- i*exp(-ik_N T)*Res_k Gplus is the frozen canonical upper summand.
The opposite reflected residue sign cancels the upper orientation factor. -/
theorem horizon_upper_modes_term_eq_canonical (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (n : ℕ) (X Y T : ℝ) :
    horizonUpperModesTerm p ell hell n X Y T =
      horizonPhysicalMode p ell (horizonUpperModesIndex p ell n) X Y 1 T := by
  unfold horizonUpperModesTerm
  rw [horizon_upper_modes_exponential,horizon_upper_modes_residue_eq_neg_product]
  unfold horizonPhysicalMode
  simp only [mul_one]
  ring

end RWZ
