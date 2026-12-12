import RWZ.SpecialFrequencyFullKernelFinitePart
import RWZ.DarbouxGreen

namespace RWZ
open Set Filter GreenKernel
open scoped Topology
set_option maxHeartbeats 1400000

noncomputable def fullKernelFiniteIN : ClassicalSolution (fun X => 16+(physicalRW 6 X:ℂ)) :=
  classicalOfState (by have := physical_rw_continuous 6; fun_prop) (chFiniteField 6 8)
    (fun X => by
      have hh := ((ch_phi_derivative (by norm_num : (6:ℝ) ≤ 6) X).differentiableAt.hasDerivAt).add
        (((ch_psi_derivative (by norm_num : (6:ℝ) ≤ 6) X).differentiableAt.hasDerivAt).const_mul (chSelected 6 8))
      rw [←co_finite_horizon_basis] at hh
      exact hh.differentiableAt.hasDerivAt)
    (fun X => by
      convert ch_actual_field_equation (by norm_num : (6:ℝ) ≤ 6) 8
        (by norm_num) (by norm_num [darbouxGamma]) X using 1 <;> norm_num [darbouxGamma])

noncomputable def fullKernelFiniteUP : ClassicalSolution (fun X => 16+(physicalRW 6 X:ℂ)) :=
  classicalOfState (by have := physical_rw_continuous 6; fun_prop) coRealU
    (fun X => (co_real_derivative X).differentiableAt.hasDerivAt)
    (fun X => by
      have hd : deriv coRealU = coRealPrime := funext (fun Y => (co_real_derivative Y).deriv)
      rw [hd]
      exact co_real_prime_derivative X)

theorem full_kernel_finite_denominator :
    denominator fullKernelFiniteIN fullKernelFiniteUP = (700009:ℂ)/917504 := by
  change wronskian (chFiniteField 6 8 0) (deriv (chFiniteField 6 8) 0) (coRealU 0) (deriv coRealU 0) = _
  rw [(co_real_derivative 0).deriv]
  exact co_finite_denominator 0

theorem full_kernel_rw_source_kernel (X Y : ℝ) :
    fullKernelRWValue X Y = radialKernel fullKernelFiniteIN fullKernelFiniteUP X Y := by
  change _ = fullKernelFiniteIN.value (min X Y)*fullKernelFiniteUP.value (max X Y)/
    denominator fullKernelFiniteIN fullKernelFiniteUP
  rw [full_kernel_finite_denominator]
  rfl

/-- The selected limiting RW kernel retains the unit +source jump. -/
theorem full_kernel_rw_source_jump (Y : ℝ) :
    derivWithin (fun X => fullKernelRWValue X Y) (Ici Y) Y-
      derivWithin (fun X => fullKernelRWValue X Y) (Iic Y) Y = 1 := by
  simp_rw [full_kernel_rw_source_kernel]
  exact radialKernel_derivative_jump _ _ (by rw [full_kernel_finite_denominator]; norm_num) Y

theorem full_kernel_Z_residue_separated (X Y : ℝ) :
    fullKernelZResidue X Y = (chSelected 6 8/(28*((700009:ℂ)/917504)))*
      fullKernelZUp X*fullKernelZUp Y := by
  rcases le_total X Y with h|h
  · simp only [fullKernelZResidue,min_eq_left h,max_eq_right h,fullKernelZUp]
    ring
  · simp only [fullKernelZResidue,min_eq_right h,max_eq_left h,fullKernelZUp]
    ring

/-- The polar pole residue is a smooth homogeneous product, hence supplies
no extra delta/source jump at the contact point. -/
theorem full_kernel_polar_residue_derivative (X Y : ℝ) :
    HasDerivAt (fun Z => fullKernelZResidue Z Y)
      (physicalDarbouxU 6 X*fullKernelZResidue X Y) X := by
  have he : (fun Z => fullKernelZResidue Z Y) = fun Z =>
      (chSelected 6 8/(28*((700009:ℂ)/917504)))*fullKernelZUp Z*fullKernelZUp Y :=
    funext (fun Z => full_kernel_Z_residue_separated Z Y)
  rw [he]
  convert ((full_kernel_ZUp_derivative X).const_mul _).mul_const (fullKernelZUp Y) using 1
  rw [full_kernel_Z_residue_separated X Y]
  ring

theorem full_kernel_polar_residue_source_jump (Y : ℝ) :
    derivWithin (fun X => fullKernelZResidue X Y) (Ici Y) Y-
      derivWithin (fun X => fullKernelZResidue X Y) (Iic Y) Y = 0 := by
  have hd := full_kernel_polar_residue_derivative Y Y
  rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici Y Y left_mem_Ici),
    hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic Y Y right_mem_Iic)]
  ring

/-- Ordinary nearby polar kernels keep source +1. The actual nonzero W
limit supplies eventual nonvanishing; no lower-bank nonvanishing premise. -/
theorem full_kernel_polar_eventual_source {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (Y : ℝ) :
    ∀ᶠ s in 𝓝[ExteriorJost.rayDampingDomain σ] (-4:ℂ),
      derivWithin (fun X => ContinuedUP.green .polar 2 (by norm_num) σ s X Y) (Ici Y) Y-
        derivWithin (fun X => ContinuedUP.green .polar 2 (by norm_num) σ s X Y) (Iic Y) Y = 1 := by
  filter_upwards [(full_kernel_polar_W_limit hσ).eventually_ne (by norm_num : (700009:ℂ)/917504 ≠ 0)] with s hs
  exact ContinuedUP.green_source_jump .polar 2 (by norm_num) σ s hs Y

end RWZ
#print axioms RWZ.full_kernel_rw_source_jump
#print axioms RWZ.full_kernel_polar_residue_source_jump
