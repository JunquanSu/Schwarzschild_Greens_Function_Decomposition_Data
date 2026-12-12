import RWZ.HorizonSplitResidueUpperModesLower
import RWZ.PhysicalMass

namespace RWZ
open Set Filter MeasureTheory Finset
open scoped Topology

theorem horizon_upper_modes_control_free_start : horizonUpperModesStart (fun _ => 0) = 1 := by
  norm_num [horizonUpperModesStart,potentialMass]

theorem horizon_upper_modes_control_ell2_start (p : Parity) :
    horizonUpperModesStart (physicalPotential p 2) = 10 := by
  rw [horizonUpperModesStart,physical_potential_mass p 2 (by decide)]
  norm_num [multipoleL]

theorem horizon_upper_modes_control_ell2_first (p : Parity) :
    horizonUpperModesIndex p 2 0 = 10 ∧ horizonUpperModesFrequency p 2 0 = 5*Complex.I := by
  have hn : horizonUpperModesIndex p 2 0 = 10 := by
    simp [horizonUpperModesIndex,horizon_upper_modes_control_ell2_start]
  refine ⟨hn,?_⟩
  rw [horizonUpperModesFrequency,hn]
  norm_num
  ring

theorem horizon_upper_modes_control_missing_one_rejected (p : Parity) :
    ¬potentialMass (physicalPotential p 2) < (9:ℝ)/2 := by
  rw [physical_potential_mass p 2 (by decide)]
  norm_num [multipoleL]

theorem horizon_upper_modes_control_wrong_start_rejected (p : Parity) :
    horizonUpperModesStart (physicalPotential p 2) ≠ 6 ∧
    horizonUpperModesStart (physicalPotential p 2) ≠ 9 := by
  rw [horizon_upper_modes_control_ell2_start]
  norm_num

theorem horizon_upper_modes_control_orientation :
    Complex.I*(-Complex.I) = 1 ∧ (-Complex.I)*(-Complex.I) = -1 := by
  constructor <;> simp

/-- Concrete actual-residue suffix tests use physical ell=2 for either parity,
X=Y=-1: strict T=1, ordered/nonabsolute T=2, exterior term failure T=3. -/
theorem horizon_upper_modes_control_strict (p : Parity) :
    Summable (fun n => ‖horizonUpperModesTerm p 2 (by decide) n (-1) (-1) 1‖) :=
  horizon_upper_modes_strict p 2 (by decide) (-1) (-1) 1 (by norm_num)

theorem horizon_upper_modes_control_endpoint (p : Parity) :
    (∃ l : ℂ, Tendsto (fun n => ∑ j ∈ range n, horizonUpperModesTerm p 2 (by decide) j (-1) (-1) 2) atTop (𝓝 l)) ∧
    ¬Summable (fun n => ‖horizonUpperModesTerm p 2 (by decide) n (-1) (-1) 2‖) := by
  simpa only [show -((-1:ℝ)+(-1)) = (2:ℝ) by norm_num] using
    horizon_upper_modes_endpoint p 2 (by decide) (-1) (-1)

theorem horizon_upper_modes_control_exterior (p : Parity) :
    ¬Tendsto (fun n => horizonUpperModesTerm p 2 (by decide) n (-1) (-1) 3) atTop (𝓝 0) :=
  horizon_upper_modes_fail_term_test p 2 (by decide) (-1) (-1) 3 (by norm_num)

theorem horizon_upper_modes_wrong_orientation_rejected (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (n : ℕ) (X Y T : ℝ) (hR : horizonUpperModesResidue p ell hell n X Y ≠ 0) :
    (-Complex.I)*Complex.exp (-Complex.I*horizonUpperModesFrequency p ell n*(T:ℂ))*
      horizonUpperModesResidue p ell hell n X Y ≠ horizonUpperModesTerm p ell hell n X Y T := by
  intro he
  have hne : horizonUpperModesTerm p ell hell n X Y T ≠ 0 :=
    mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)) hR
  apply hne
  unfold horizonUpperModesTerm at he ⊢
  linear_combination -(1/2:ℂ)*he

end RWZ
