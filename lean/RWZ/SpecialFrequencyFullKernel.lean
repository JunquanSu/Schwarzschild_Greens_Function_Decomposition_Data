import RWZ.SpecialFrequencyFullKernelSource

/-! Actual ell2 whole RW finite bank and polar common leading pole.
Finite parts retain their explicit ACTUAL bank-frequency derivative input;
existence and inequality of these derivatives are separate OPEN obligations.
-/
namespace RWZ
open Set Filter ExteriorJost
open scoped Topology
set_option maxHeartbeats 1500000

theorem full_kernel_polar_residue_exact (X Y : ℝ) :
    fullKernelZResidue X Y = -(162845949952:ℂ)/
      (2100027*(Real.exp 8:ℂ)*(specialXi 6 (min X Y):ℂ)*(specialXi 6 (max X Y):ℂ)) := by
  dsimp [fullKernelZResidue,fullKernelZUp]
  rw [ch_exact_actual_ch]
  ring

/-- The EXISTING actual N8 polar source residue is identified through the
proved canonical transformation and actual Laurent limit, without importing
an evaluated source table or desired coefficient as a premise. -/
theorem full_kernel_polar_actual_source_residue :
    physicalSourceResidue (physicalZerilliCoeff 2) 8 = chSelected 6 8/49 := by
  letI : NeBot (𝓝[rayDampingDomain 1] (-4:ℂ)) :=
    strict_boundary_filter_neBot (Or.inl rfl) (by rw [(co_as_damping (Or.inl rfl)).1])
  have h := (special_ell_two_polar_laurent 0).mono_left (full_kernel_bank_le_punctured 1)
  norm_num only [show ((6-2)/2:ℝ) = 2 by norm_num] at h
  have hh := full_kernel_polar_incoming_residue (Or.inl rfl) 0
  simp only [full_kernel_incoming_polar] at hh
  have he := tendsto_nhds_unique h hh
  have hn : (specialXi 6 0:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (special_xi_positive (by norm_num) 0).ne'
  dsimp [specialInverseXi] at he
  norm_num at he
  apply (eq_div_iff (by norm_num : (49:ℂ) ≠ 0)).mpr
  field_simp [hn] at he
  apply mul_right_cancel₀ hn
  linear_combination he

theorem full_kernel_polar_actual_source_residue_exact :
    physicalSourceResidue (physicalZerilliCoeff 2) 8 = -(310604:ℂ)/(147*(Real.exp 8:ℂ)) := by
  rw [full_kernel_polar_actual_source_residue,ch_exact_actual_ch]
  ring

/-- Frequency Jacobian: k=i*s turns the s-residue into i times that residue.
The physical source normalization is unchanged by this algebraic rewrite. -/
theorem full_kernel_frequency_residue_scaling (k R : ℂ) :
    R/(-Complex.I*k+4) = (Complex.I*R)/(k+4*Complex.I) := by
  have he : -Complex.I*k+4 = -Complex.I*(k+4*Complex.I) := by
    ring_nf
    simp [sub_eq_add_neg]
    <;> ring
  rw [he]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_neg,Complex.inv_I,neg_neg]
  ring

end RWZ
#print axioms RWZ.full_kernel_polar_residue_exact
#print axioms RWZ.full_kernel_polar_actual_source_residue_exact
