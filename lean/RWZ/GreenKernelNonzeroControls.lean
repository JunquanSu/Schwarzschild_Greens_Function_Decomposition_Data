import RWZ.GreenKernelIdentification
import RWZ.GreenKernelControls
import RWZ.PhysicalMass

/-! Executed exact controls on an actual, nonzero gravitational RW potential.
No numerical solver, assumed Wronskian or assumed inverse identity is used.
-/
namespace RWZ.GreenKernel.NonzeroControls
open Set Filter MeasureTheory
open scoped Topology

noncomputable def controlPotential : ℝ → ℝ := physicalPotential .axial 2

theorem control_mass : potentialMass controlPotential = 9/2 := by
  have he := physical_potential_mass .axial 2 (by decide)
  norm_num [controlPotential,multipoleL] at he ⊢
  exact he

theorem control_nonzero : controlPotential ≠ 0 := by
  intro he
  have hp := (physical_potential_properties .axial 2 (by decide)).2.2 0
  change 0 < controlPotential 0 at hp
  rw [he] at hp
  norm_num at hp

theorem control_continuous : Continuous controlPotential :=
  (physical_potential_properties .axial 2 (by decide)).1
theorem control_integrable : Integrable controlPotential :=
  (physical_potential_properties .axial 2 (by decide)).2.1
theorem control_frequency : 0 < (5:ℂ).re := by norm_num
theorem control_small : potentialMass controlPotential < ‖(5:ℂ)‖ := by
  rw [control_mass]
  norm_num

noncomputable def controlIN :=
  inSolution control_frequency control_integrable control_continuous control_small
noncomputable def controlUP :=
  upSolution control_frequency control_integrable control_continuous control_small

theorem control_W_nonzero : denominator controlIN controlUP ≠ 0 :=
  in_up_denominator_ne_zero control_frequency control_integrable control_continuous control_small

/-- Every source and observer: actual nonzero-potential quotient equals the
actual pre-existing Born sum, at the explicit frequency k=5i. -/
theorem nonzero_RW_identification (x y : ℝ) :
    radialKernel controlIN controlUP x y =
      ∑' n, bornTerm controlPotential (Complex.I*5) y n x :=
  unitKernel_eq_born control_frequency control_integrable control_continuous control_small x y

theorem nonzero_RW_diagonal_bound (x : ℝ) :
    ‖radialKernel controlIN controlUP x x‖ ≤ 2/11 := by
  have hb := unitKernel_bound control_frequency control_integrable control_continuous control_small x x
  norm_num [control_mass] at hb
  exact hb

/-- Exact corruption control on that same nonzero physical potential:
changing only W to -W makes the actual derivative jump fail +1. -/
theorem nonzero_RW_wrong_W_rejected (y : ℝ) :
    derivWithin (fun x => kernel controlIN.value controlUP.value
        (-denominator controlIN controlUP) x y) (Ici y) y -
      derivWithin (fun x => kernel controlIN.value controlUP.value
        (-denominator controlIN controlUP) x y) (Iic y) y ≠ 1 :=
  reversed_denominator_not_unit_jump controlIN controlUP control_W_nonzero y

/-- The previously checked free quotient is now also obtained from the
actual constructed, unit-normalized classical solution pair. -/
theorem actual_zero_potential_identification {z : ℂ} (hz : 0 < z.re) (x y : ℝ) :
    unitKernel hz (V:=fun _=>0) (by simp) continuous_const
      (by
        have hz0 : z ≠ 0 := by intro he; simp [he] at hz
        simpa [potentialMass] using norm_pos_iff.mpr hz0) x y =
      freeKernel (Complex.I*z) x y := by
  rw [unitKernel_eq_born, Controls.zero_born_sum_eq_free]

end RWZ.GreenKernel.NonzeroControls

#print axioms RWZ.GreenKernel.NonzeroControls.nonzero_RW_identification
#print axioms RWZ.GreenKernel.NonzeroControls.nonzero_RW_diagonal_bound
#print axioms RWZ.GreenKernel.NonzeroControls.nonzero_RW_wrong_W_rejected
#print axioms RWZ.GreenKernel.NonzeroControls.actual_zero_potential_identification
