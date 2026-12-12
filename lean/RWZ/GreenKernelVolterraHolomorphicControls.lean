import RWZ.GreenKernelVolterraHolomorphicGreen
import RWZ.GreenKernelVolterraEnergyControls

namespace RWZ.GreenKernel.Volt.Hol.Controls
open Set Filter MeasureTheory
open scoped Topology

theorem old_mass_cutoff_fails :
    ¬ potentialMass (physicalPotential .axial 2) < ‖(1:ℂ)‖ :=
  Volt.Controls.old_domain_fails_at_one

theorem actual_IN_state_analytic_at_one (X : ℝ) :
    AnalyticAt ℂ
      (fun s => (complexHorizonIN (physicalPotential .axial 2) s X,
        deriv (complexHorizonIN (physicalPotential .axial 2) s) X)) (1:ℂ) :=
  full_state_analytic (physical_potential_properties .axial 2 (by decide)).2.1
    (physical_potential_properties .axial 2 (by decide)).1 X 1
    (by norm_num [complexHorizonHalfPlane])

theorem actual_flux_analytic_at_one (X : ℝ) :
    AnalyticAt ℂ (fun s => complexHorizonFlux (physicalPotential .axial 2) s X) (1:ℂ) :=
  (flux_holomorphic (physical_potential_properties .axial 2 (by decide)).2.1
    (physical_potential_properties .axial 2 (by decide)).1 X).analyticOnNhd
    complex_horizon_halfplane_open 1 (by norm_num [complexHorizonHalfPlane])

/-- The analytic function is exactly MAIN's actual kernel at every upper
parameter, including s=1 outside the old mass cutoff. -/
theorem actual_kernel_analytic_at_one (X Y : ℝ) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 1 ∧
      ∀ s (hs : 0 < s.re), F s = upperPhysicalKernel .axial 2 (by decide) s hs X Y := by
  refine ⟨_,physical_quotient_analytic .axial 2 (by decide) X Y 1
    (by norm_num [complexHorizonHalfPlane]),?_⟩
  intro s hs
  exact (upperPhysicalKernel_value .axial 2 (by decide) s hs X Y).symm

/-- A wrong W sign preserves holomorphy but reverses the physical source.
The exact source test rejects it at the same nonzero RW input. -/
theorem wrong_source_sign_rejected (Y : ℝ) :
    derivWithin (fun X => -upperPhysicalKernel .axial 2 (by decide) (1:ℂ) (by norm_num) X Y)
      (Ici Y) Y -
    derivWithin (fun X => -upperPhysicalKernel .axial 2 (by decide) (1:ℂ) (by norm_num) X Y)
      (Iic Y) Y ≠ 1 := by
  have he : (fun X => -upperPhysicalKernel .axial 2 (by decide) (1:ℂ) (by norm_num) X Y) =
      (fun X => kernel EnergyControls.RW_IN.value EnergyControls.RW_UP.value
        (-denominator EnergyControls.RW_IN EnergyControls.RW_UP) X Y) := by
    funext X
    change -(kernel EnergyControls.RW_IN.value EnergyControls.RW_UP.value
      (denominator EnergyControls.RW_IN EnergyControls.RW_UP) X Y) = _
    simp only [kernel,div_neg]
  simpa only [he] using EnergyControls.wrong_W_sign_rejected Y

end RWZ.GreenKernel.Volt.Hol.Controls

#print axioms RWZ.GreenKernel.Volt.Hol.Controls.actual_IN_state_analytic_at_one
#print axioms RWZ.GreenKernel.Volt.Hol.Controls.actual_flux_analytic_at_one
#print axioms RWZ.GreenKernel.Volt.Hol.Controls.actual_kernel_analytic_at_one
#print axioms RWZ.GreenKernel.Volt.Hol.Controls.wrong_source_sign_rejected
