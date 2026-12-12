import RWZ.GreenKernelVolterraPhysical
import RWZ.GreenKernelVolterraControls

namespace RWZ.GreenKernel.Volt.EnergyControls
open Set Filter MeasureTheory
open scoped Topology

noncomputable def RW_IN := inClassical (s:=1) (by norm_num) one_ne_zero
  (physical_potential_properties .axial 2 (by decide)).2.1
  (physical_potential_properties .axial 2 (by decide)).1
noncomputable def RW_UP := upClassical (s:=1) (by norm_num) one_ne_zero
  (physical_potential_properties .axial 2 (by decide)).2.1
  (physical_potential_properties .axial 2 (by decide)).1

/-- W is nonzero at s=1 although the actual physical mass is 9/2. -/
theorem RW_W_outside_old_domain : denominator RW_IN RW_UP ≠ 0 :=
  physical_all_UHP_W_nonzero .axial 2 (by decide) (by norm_num)

theorem wrong_W_sign_rejected (Y : ℝ) :
    derivWithin (fun X => kernel RW_IN.value RW_UP.value (-denominator RW_IN RW_UP) X Y)
      (Ici Y) Y -
    derivWithin (fun X => kernel RW_IN.value RW_UP.value (-denominator RW_IN RW_UP) X Y)
      (Iic Y) Y ≠ 1 :=
  reversed_denominator_not_unit_jump RW_IN RW_UP RW_W_outside_old_domain Y

noncomputable def complexFrequency : ℂ := 1+2*Complex.I

/-- Re(s^2)<0: this control cannot be justified by assuming a positive
real coefficient s^2. The divided-current energy handles complex s. -/
theorem complex_square_negative : (complexFrequency^2).re = -3 := by
  norm_num [complexFrequency,pow_two,Complex.mul_re,Complex.mul_im]

theorem polar_complex_W_nonzero :
    denominator
      (inClassical (s:=complexFrequency) (by norm_num [complexFrequency])
        (by intro he; have hr:=congrArg Complex.re he; norm_num [complexFrequency] at hr)
        (physical_potential_properties .polar 2 (by decide)).2.1
        (physical_potential_properties .polar 2 (by decide)).1)
      (upClassical (s:=complexFrequency) (by norm_num [complexFrequency])
        (by intro he; have hr:=congrArg Complex.re he; norm_num [complexFrequency] at hr)
        (physical_potential_properties .polar 2 (by decide)).2.1
        (physical_potential_properties .polar 2 (by decide)).1) ≠ 0 :=
  physical_all_UHP_W_nonzero .polar 2 (by decide) (by norm_num [complexFrequency])

end RWZ.GreenKernel.Volt.EnergyControls

#print axioms RWZ.GreenKernel.Volt.EnergyControls.RW_W_outside_old_domain
#print axioms RWZ.GreenKernel.Volt.EnergyControls.wrong_W_sign_rejected
#print axioms RWZ.GreenKernel.Volt.EnergyControls.polar_complex_W_nonzero
