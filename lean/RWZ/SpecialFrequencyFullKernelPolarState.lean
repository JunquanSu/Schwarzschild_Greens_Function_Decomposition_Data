import RWZ.SpecialFrequencyFullKernelParity

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology
set_option maxHeartbeats 1500000

noncomputable def fullKernelZUp (X : ℝ) : ℂ := 4/(specialXi 6 X:ℂ)

theorem full_kernel_ZUp_inverse (X : ℝ) :
    fullKernelZUp X = (4/7:ℂ)*specialInverseXi 6 X := by
  dsimp [fullKernelZUp,specialInverseXi]
  norm_num
  ring

theorem full_kernel_ZUp_derivative (X : ℝ) :
    HasDerivAt fullKernelZUp (physicalDarbouxU 6 X*fullKernelZUp X) X := by
  have he : fullKernelZUp = fun Y => (4/7:ℂ)*specialInverseXi 6 Y := funext full_kernel_ZUp_inverse
  rw [he]
  convert (special_inverse_xi_derivative (by norm_num : (6:ℝ) ≤ 6) X).const_mul (4/7:ℂ) using 1
  ring

theorem full_kernel_ZUp_equation (X : ℝ) :
    HasDerivAt (deriv fullKernelZUp) ((16+(physicalZerilli 2 X:ℂ))*fullKernelZUp X) X := by
  have he : fullKernelZUp = fun Y => (4/7:ℂ)*specialInverseXi 6 Y := funext full_kernel_ZUp_inverse
  have hd : deriv fullKernelZUp = fun Y => (4/7:ℂ)*deriv (specialInverseXi 6) Y := by
    funext Y
    rw [he]
    exact ((special_inverse_xi_derivative (by norm_num : (6:ℝ) ≤ 6) Y).differentiableAt.hasDerivAt.const_mul _).deriv
  rw [hd]
  have hh := (special_inverse_xi_equation (by norm_num : (6:ℝ) ≤ 6) X).const_mul (4/7:ℂ)
  norm_num [darbouxGamma] at hh
  convert hh using 1
  rw [full_kernel_ZUp_inverse]
  ring

theorem full_kernel_DU (X : ℝ) :
    coRealPrime X+physicalDarbouxU 6 X*coRealU X = 32/(specialXi 6 X:ℂ) := by
  have hn : (specialXi 6 X:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (special_xi_positive (by norm_num) X).ne'
  apply (eq_div_iff hn).mpr
  have hw := co_xi_wronskian X
  rw [(special_xi_derivative (by norm_num) X).deriv] at hw
  push_cast at hw
  dsimp [physicalDarbouxU]
  linear_combination hw

/-- Actual closed polar UP at AS, with BOTH spatial rows. Its restorer is
4-s=8. It is 4/xi, rather than the horizon-normalized inverse seed 7/xi. -/
theorem full_kernel_ZUp_anchor {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    (ContinuedUP.value .polar 2 σ (-4) 1,ContinuedUP.first .polar 2 σ (-4) 1) =
      (fullKernelZUp 1,physicalDarbouxU 6 1*fullKernelZUp 1) := by
  have hp := full_kernel_up_parity_anchor hσ (by norm_num : (-4:ℂ) ≠ 0)
    (by rw [(co_as_damping hσ).1])
  have hr := co_actual_global_state hσ 1
  rw [show ContinuedUP.value .axial 2 σ (-4) 1 = coRealU 1 from congrArg Prod.fst hr,
    show ContinuedUP.first .axial 2 σ (-4) 1 = coRealPrime 1 from congrArg Prod.snd hr] at hp
  norm_num at hp
  have h0 : ContinuedUP.value .polar 2 σ (-4) 1 = fullKernelZUp 1 := by
    rw [full_kernel_DU 1] at hp
    dsimp [fullKernelZUp]
    linear_combination hp.1/8
  apply Prod.ext h0
  have h1 := hp.2
  rw [show physicalDarbouxU 6 1^2*coRealU 1+physicalDarbouxU 6 1*coRealPrime 1 =
      physicalDarbouxU 6 1*(coRealPrime 1+physicalDarbouxU 6 1*coRealU 1) by ring,
    ←hp.1,h0] at h1
  linear_combination h1/8

theorem full_kernel_ZUp_global {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X : ℝ) :
    ContinuedUP.state .polar 2 σ (-4) X =
      (fullKernelZUp X,physicalDarbouxU 6 X*fullKernelZUp X) := by
  have hseed := full_kernel_ZUp_anchor hσ
  rw [←(full_kernel_ZUp_derivative 1).deriv] at hseed
  change ContinuedUP.state .polar 2 σ (-4) 1 = _ at hseed
  have hraw := (ContinuedUP.state_initial .polar 2 σ (-4)).symm.trans hseed
  change physicalRadialPropagator (physicalPotential .polar 2) (-4) 1 X _ = _
  rw [hraw]
  have hV : physicalPotential .polar 2 = physicalZerilli 2 := by funext Y; norm_num [physicalPotential,multipoleL]
  rw [hV]
  have he := physical_radial_propagator_reproduces (physical_zerilli_continuous (by norm_num : (2:ℝ) ≤ 2)) (-4) 1
    (fun Y => (full_kernel_ZUp_derivative Y).differentiableAt.hasDerivAt)
    (fun Y => by convert full_kernel_ZUp_equation Y using 1 <;> norm_num) X
  simpa only [(full_kernel_ZUp_derivative X).deriv] using he

theorem full_kernel_polar_UP_limit {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X : ℝ) :
    Tendsto (fun s => ContinuedUP.value .polar 2 σ s X)
      (𝓝[rayDampingDomain σ] (-4:ℂ)) (𝓝 (fullKernelZUp X)) := by
  have hh := ContinuedUP.state_strict_boundary_limit .polar 2 (by norm_num) hσ
    (by norm_num : (-4:ℂ) ≠ 0) (by rw [(co_as_damping hσ).1]) X
  rw [full_kernel_ZUp_global hσ X] at hh
  exact (continuous_fst.tendsto _).comp hh

theorem full_kernel_DF (X : ℝ) :
    deriv (chFiniteField 6 8) X+physicalDarbouxU 6 X*chFiniteField 6 8 X =
      chSelected 6 8/(7*(specialXi 6 X:ℂ)) := by
  have hph := (ch_phi_derivative (by norm_num : (6:ℝ) ≤ 6) X).differentiableAt.hasDerivAt
  have hps := (ch_psi_derivative (by norm_num : (6:ℝ) ≤ 6) X).differentiableAt.hasDerivAt
  have hd : deriv (chFiniteField 6 8) X = deriv (chPhi 6) X+chSelected 6 8*deriv (chPsi 6) X := by
    rw [co_finite_horizon_basis]
    exact (hph.add (hps.const_mul _)).deriv
  rw [hd,(ch_phi_derivative (by norm_num) X).deriv,(ch_psi_derivative (by norm_num) X).deriv,
    co_finite_horizon_basis]
  have hn : (specialXi 6 X:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (special_xi_positive (by norm_num) X).ne'
  dsimp [chPsi,chPhi,chDensity]
  push_cast
  norm_num
  have hcancel : (specialXi 6 X:ℂ)^2*(specialXi 6 X:ℂ)⁻¹^2 = 1 := by
    rw [←mul_pow,mul_inv_cancel₀ hn]
    norm_num
  field_simp [hn]
  linear_combination chSelected 6 8*hcancel

/-- Actual polar horizon Laurent row on either strict bank. The residue is
derived from the actual canonical Darboux identity and selected RW limit. -/
theorem full_kernel_polar_incoming_residue {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X : ℝ) :
    Tendsto (fun s => (s+4)*(ContinuedUP.incoming .polar 2 (by norm_num) s).value X)
      (𝓝[rayDampingDomain σ] (-4:ℂ)) (𝓝 (chSelected 6 8/(7*(specialXi 6 X:ℂ)))) := by
  have hh := (full_kernel_rw_incoming_state_limit X).mono_left (full_kernel_bank_le_punctured σ)
  have ht := ((continuous_snd.tendsto _).comp hh).add
    (((continuous_fst.tendsto _).comp hh).const_mul (physicalDarbouxU 6 X))
  rw [full_kernel_DF X] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (full_kernel_incoming_parity hσ X hs).symm.trans (by ring)

end RWZ
#print axioms RWZ.full_kernel_ZUp_global
#print axioms RWZ.full_kernel_polar_incoming_residue
