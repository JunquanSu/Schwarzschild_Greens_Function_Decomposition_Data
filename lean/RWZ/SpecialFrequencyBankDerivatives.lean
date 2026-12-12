import RWZ.SpecialFrequencyBankDerivativesNumerator

/-! Actual ell2 AS bank-derivative/finite-part existence milestone. No
nonzero derivative difference, simple cut zero or distinctness is asserted. -/
namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 1500000

noncomputable def bankDerivativeFinitePart (σ : ℝ) (X Y : ℝ) : ℂ :=
  bankDerivativeNumeratorFirst σ X Y/8+fullKernelZResidue X Y/8

/-- UNCONDITIONAL actual polar finite part on either actual bank. The
frozen FullKernel derivative hypothesis is discharged by the fixed tilted
physical Jost/finite-descent germ and actual selected horizon germs. -/
theorem bank_derivative_actual_finite_part {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X Y : ℝ) :
    Tendsto (fun s => ContinuedUP.green .polar 2 (by norm_num) σ s X Y-
      fullKernelZResidue X Y/(s+4)) (𝓝[ExteriorJost.rayDampingDomain σ] (-4:ℂ))
      (𝓝 (bankDerivativeFinitePart σ X Y)) :=
  full_kernel_finite_part_of_bank_derivative hσ X Y _ (bank_derivative_actual_numerator hσ X Y)

theorem bank_derivative_both_finite_parts (X Y : ℝ) :
    Tendsto (fun s => ContinuedUP.green .polar 2 (by norm_num) 1 s X Y-
      fullKernelZResidue X Y/(s+4)) (𝓝[ExteriorJost.rayDampingDomain 1] (-4:ℂ))
      (𝓝 (bankDerivativeFinitePart 1 X Y)) ∧
    Tendsto (fun s => ContinuedUP.green .polar 2 (by norm_num) (-1) s X Y-
      fullKernelZResidue X Y/(s+4)) (𝓝[ExteriorJost.rayDampingDomain (-1)] (-4:ℂ))
      (𝓝 (bankDerivativeFinitePart (-1) X Y)) :=
  ⟨bank_derivative_actual_finite_part (Or.inl rfl) X Y,
    bank_derivative_actual_finite_part (Or.inr rfl) X Y⟩

/-- Exact ACTUAL bank derivative representation; its right side is NOT
proved nonzero. This does not assert a simple zero of q_RW. -/
theorem bank_derivative_finite_part_difference (X Y : ℝ) :
    bankDerivativeFinitePart 1 X Y-bankDerivativeFinitePart (-1) X Y =
      (bankDerivativeNumeratorFirst 1 X Y-bankDerivativeNumeratorFirst (-1) X Y)/8 := by
  dsimp [bankDerivativeFinitePart]
  ring

noncomputable def bankDerivativeRWGreen (σ : ℝ) (X Y : ℝ) (s : ℂ) : ℂ :=
  (bankDerivativeHorizonState (min X Y) s).1*(bankDerivativeUPState .axial 2 σ s (max X Y)).1/
    bankDerivativeW σ s

theorem bank_derivative_RW_green_analytic {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X Y : ℝ) :
    AnalyticAt ℂ (bankDerivativeRWGreen σ X Y) (-4) := by
  have hH := bank_derivative_horizon_analytic (min X Y)
  have hU := bank_derivative_UP_disk .axial 2 (by norm_num) hσ (max X Y) (-4) (by simp)
  have h0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hH
  have u0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hU
  apply (h0.mul u0).div (bank_derivative_W_analytic hσ)
  rw [bank_derivative_W_at_AS hσ]
  norm_num

theorem bank_derivative_RW_green_eventually {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X Y : ℝ) :
    bankDerivativeRWGreen σ X Y =ᶠ[𝓝[ExteriorJost.rayDampingDomain σ] (-4:ℂ)]
      (fun s => ContinuedUP.green .axial 2 (by norm_num) σ s X Y) := by
  filter_upwards [bank_derivative_UP_eventually .axial 2 (by norm_num) hσ (max X Y),
    bank_derivative_W_eventually hσ,self_mem_nhdsWithin] with s hU hW hs
  rw [bankDerivativeRWGreen,bank_derivative_horizon_overlap (min X Y) (bank_derivative_bank_ne_AS hs),hU,hW,
    ContinuedUP.green_quotient]
  rfl

theorem bank_derivative_RW_green_at_AS {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X Y : ℝ) :
    bankDerivativeRWGreen σ X Y (-4) = fullKernelRWValue X Y := by
  rw [bankDerivativeRWGreen,bank_derivative_horizon_at_AS,
    bank_derivative_UP_at_AS .axial 2 (by norm_num) hσ,co_actual_global_state hσ (max X Y),
    bank_derivative_W_at_AS hσ]
  rfl

/-- The actual RW WHOLE kernel has a genuine bank frequency derivative
at the SELECTED finite extension, rather than its raw resonant assignment. -/
theorem bank_derivative_RW_green_frequency_limit {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X Y : ℝ) :
    Tendsto (fun s => (ContinuedUP.green .axial 2 (by norm_num) σ s X Y-fullKernelRWValue X Y)/(s+4))
      (𝓝[ExteriorJost.rayDampingDomain σ] (-4:ℂ))
      (𝓝 (deriv (bankDerivativeRWGreen σ X Y) (-4))) := by
  have hd := (bank_derivative_RW_green_analytic hσ X Y).differentiableAt.hasDerivAt
  have ht := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (full_kernel_bank_le_punctured σ)
  simp only [slope_fun_def_field,sub_neg_eq_add,bank_derivative_RW_green_at_AS hσ X Y] at ht
  apply ht.congr'
  filter_upwards [bank_derivative_RW_green_eventually hσ X Y] with s hs
  simp only [slope_fun_def_field,sub_neg_eq_add,hs]

end RWZ
#print axioms RWZ.bank_derivative_both_finite_parts
#print axioms RWZ.bank_derivative_RW_green_frequency_limit
