import RWZ.PhysicalUpperKernel
import RWZ.GreenKernelVolterraEnergyControls

namespace RWZ
open Filter Set
open scoped Topology

/-- Actual nonzero physical potential and a frequency outside the old
construction domain; the source and canonical identities still hold. -/
theorem upper_kernel_control_source_below_mass (p : Parity) (Y : ℝ) :
    derivWithin (fun X => upperPhysicalKernel p 2 (by norm_num) 1 (by norm_num) X Y) (Ici Y) Y-
      derivWithin (fun X => upperPhysicalKernel p 2 (by norm_num) 1 (by norm_num) X Y) (Iic Y) Y = 1 :=
  upper_physical_kernel_source p 2 (by norm_num) 1 (by norm_num) Y

theorem upper_kernel_control_canonical_below_mass :
    canonicalHorizon (physicalRWExpansion 6) 1 = complexHorizonIN (physicalRW 6) 1 :=
  upper_kernel_canonical_eq (physicalRWExpansion 6) (physical_rw_integrable (by norm_num)) 1 (by norm_num)

theorem upper_kernel_control_old_mass_excluded : ¬(6-3/2:ℝ) < ‖(1:ℂ)‖ := by norm_num

end RWZ
