import RWZ.GreenKernelVolterraState
import RWZ.PhysicalMass

namespace RWZ.GreenKernel.Volt.Controls
open Set Filter MeasureTheory
open scoped Topology

theorem zero_term (s : ℂ) (X : ℝ) (n : ℕ) :
    complexHorizonTerm (fun _=>0) s n X = if n=0 then 1 else 0 := by
  cases n <;> simp [complexHorizonTerm]

theorem free_actual_IN (s : ℂ) (X : ℝ) :
    complexHorizonIN (fun _=>0) s X = Complex.exp (s*(X:ℂ)) := by
  simp [complexHorizonIN,complexHorizonEnvelope,zero_term]

theorem RW_mass : potentialMass (physicalPotential .axial 2) = 9/2 := by
  have he := physical_potential_mass .axial 2 (by decide)
  norm_num [multipoleL] at he ⊢
  exact he

/-- These controls lie strictly outside the old Q<|s| construction domain. -/
theorem old_domain_fails_at_one : ¬ potentialMass (physicalPotential .axial 2) < ‖(1:ℂ)‖ := by
  rw [RW_mass]
  norm_num

theorem RW_summable_at_one (X : ℝ) :
    Summable (fun n => complexHorizonTerm (physicalPotential .axial 2) (1:ℂ) n X) :=
  envelope_summable (by norm_num) one_ne_zero
    (physical_potential_properties .axial 2 (by decide)).2.1
    (physical_potential_properties .axial 2 (by decide)).1 X

theorem RW_classical_at_one (X : ℝ) :
    HasDerivAt (deriv (complexHorizonIN (physicalPotential .axial 2) (1:ℂ)))
      ((1+(physicalPotential .axial 2 X:ℂ))*
        complexHorizonIN (physicalPotential .axial 2) (1:ℂ) X) X := by
  simpa using in_second_derivative (by norm_num : 0 ≤ (1:ℂ).re) one_ne_zero
    (physical_potential_properties .axial 2 (by decide)).2.1
    (physical_potential_properties .axial 2 (by decide)).1 X

theorem RW_real_frequency_unit_state :
    Tendsto (fun X => deriv (complexHorizonIN (physicalPotential .axial 2) Complex.I) X/
      (Complex.I*Complex.exp (Complex.I*(X:ℂ)))) atBot (𝓝 1) :=
  in_derivative_unit_boundary (by norm_num) Complex.I_ne_zero
    (physical_potential_properties .axial 2 (by decide)).2.1
    (physical_potential_properties .axial 2 (by decide)).1

theorem wrong_zero_unit_limit_rejected :
    ¬ Tendsto (fun X => complexHorizonIN (physicalPotential .axial 2) (1:ℂ) X/
      Complex.exp (X:ℂ)) atBot (𝓝 0) := by
  intro h
  have ht := in_unit_boundary (by norm_num : 0 ≤ (1:ℂ).re) one_ne_zero
    (physical_potential_properties .axial 2 (by decide)).2.1
    (physical_potential_properties .axial 2 (by decide)).1
  have ht' : Tendsto (fun X => complexHorizonIN (physicalPotential .axial 2) (1:ℂ) X/
      Complex.exp (X:ℂ)) atBot (𝓝 1) := by simpa using ht
  exact one_ne_zero (tendsto_nhds_unique ht' h)

end RWZ.GreenKernel.Volt.Controls

#print axioms RWZ.GreenKernel.Volt.Controls.RW_summable_at_one
#print axioms RWZ.GreenKernel.Volt.Controls.RW_classical_at_one
#print axioms RWZ.GreenKernel.Volt.Controls.RW_real_frequency_unit_state
#print axioms RWZ.GreenKernel.Volt.Controls.wrong_zero_unit_limit_rejected
