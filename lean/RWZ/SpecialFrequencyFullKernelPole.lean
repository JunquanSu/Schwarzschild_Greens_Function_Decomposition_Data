import RWZ.SpecialFrequencyFullKernelPolarState

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology
set_option maxHeartbeats 1200000

/-- Actual ordinary continued W equality composes to the nonzero AS limit. -/
theorem full_kernel_polar_W_limit {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    Tendsto (fun s => ContinuedUP.fullW .polar 2 (by norm_num) σ s)
      (𝓝[rayDampingDomain σ] (-4:ℂ)) (𝓝 ((700009:ℂ)/917504)) := by
  apply (full_kernel_rw_W_limit hσ).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (full_kernel_W_parity hσ hs).symm

noncomputable def fullKernelZResidue (X Y : ℝ) : ℂ :=
  (chSelected 6 8/(7*(specialXi 6 (min X Y):ℂ)))*fullKernelZUp (max X Y)/
    ((700009:ℂ)/917504)

theorem full_kernel_Z_residue_nonzero (X Y : ℝ) : fullKernelZResidue X Y ≠ 0 := by
  unfold fullKernelZResidue fullKernelZUp
  apply div_ne_zero _ (by norm_num)
  apply mul_ne_zero
  · exact div_ne_zero ch_exact_actual_ch_nonzero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr (special_xi_positive (by norm_num) _).ne'))
  · exact div_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (special_xi_positive (by norm_num) _).ne')

/-- WHOLE actual polar Green kernel has a common nonzero first Laurent
coefficient in s. Neither its numerator nor W limit is a caller premise. -/
theorem full_kernel_polar_green_residue {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X Y : ℝ) :
    Tendsto (fun s => (s+4)*ContinuedUP.green .polar 2 (by norm_num) σ s X Y)
      (𝓝[rayDampingDomain σ] (-4:ℂ)) (𝓝 (fullKernelZResidue X Y)) := by
  have hi := full_kernel_polar_incoming_residue hσ (min X Y)
  have hu := full_kernel_polar_UP_limit hσ (max X Y)
  have ht := (hi.mul hu).div (full_kernel_polar_W_limit hσ) (by norm_num : (700009:ℂ)/917504 ≠ 0)
  convert ht using 1
  funext s
  rw [ContinuedUP.green_quotient]
  dsimp only [Pi.div_apply]
  ring

theorem full_kernel_polar_both_banks (X Y : ℝ) :
    Tendsto (fun s => (s+4)*ContinuedUP.green .polar 2 (by norm_num) 1 s X Y)
      (𝓝[rayDampingDomain 1] (-4:ℂ)) (𝓝 (fullKernelZResidue X Y)) ∧
    Tendsto (fun s => (s+4)*ContinuedUP.green .polar 2 (by norm_num) (-1) s X Y)
      (𝓝[rayDampingDomain (-1)] (-4:ℂ)) (𝓝 (fullKernelZResidue X Y)) ∧
    fullKernelZResidue X Y ≠ 0 :=
  ⟨full_kernel_polar_green_residue (Or.inl rfl) X Y,
    full_kernel_polar_green_residue (Or.inr rfl) X Y,full_kernel_Z_residue_nonzero X Y⟩

/-- Nonzero residue prevents a spurious finite polar bank value. The
bank filter is proved nonvacuous, not treated as an implicit assumption. -/
theorem full_kernel_polar_no_finite_limit {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X Y : ℝ) :
    ¬ ∃ c : ℂ, Tendsto (fun s => ContinuedUP.green .polar 2 (by norm_num) σ s X Y)
      (𝓝[rayDampingDomain σ] (-4:ℂ)) (𝓝 c) := by
  letI : NeBot (𝓝[rayDampingDomain σ] (-4:ℂ)) :=
    strict_boundary_filter_neBot hσ (by rw [(co_as_damping hσ).1])
  rintro ⟨c,hc⟩
  have hi : Tendsto (fun s : ℂ => s+4) (𝓝[rayDampingDomain σ] (-4:ℂ)) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds).add_const 4 :
      Tendsto (fun s : ℂ => s+4) (𝓝[rayDampingDomain σ] (-4:ℂ)) (𝓝 ((-4:ℂ)+4)))
  have hz := hi.mul hc
  simp only [zero_mul] at hz
  exact full_kernel_Z_residue_nonzero X Y (tendsto_nhds_unique
    (full_kernel_polar_green_residue hσ X Y) hz)

end RWZ
#print axioms RWZ.full_kernel_polar_both_banks
#print axioms RWZ.full_kernel_polar_no_finite_limit
