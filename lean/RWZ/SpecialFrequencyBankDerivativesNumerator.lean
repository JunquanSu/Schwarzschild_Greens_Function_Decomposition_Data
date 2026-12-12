import RWZ.SpecialFrequencyBankDerivativesHorizon

namespace RWZ
open Set Filter Metric
open scoped Topology
set_option maxHeartbeats 1600000

noncomputable def bankDerivativeW (σ : ℝ) (s : ℂ) : ℂ :=
  wronskian (bankDerivativeHorizonState 0 s).1 (bankDerivativeHorizonState 0 s).2
    (bankDerivativeUPState .axial 2 σ s 0).1 (bankDerivativeUPState .axial 2 σ s 0).2

theorem bank_derivative_W_analytic {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    AnalyticAt ℂ (bankDerivativeW σ) (-4) := by
  have hH := bank_derivative_horizon_analytic 0
  have hU := bank_derivative_UP_disk .axial 2 (by norm_num) hσ 0 (-4) (by simp)
  have h0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hH
  have h1 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hH
  have u0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hU
  have u1 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hU
  exact (h0.mul u1).sub (u0.mul h1)

theorem bank_derivative_W_at_AS {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    bankDerivativeW σ (-4) = (700009:ℂ)/917504 := by
  rw [bankDerivativeW,bank_derivative_horizon_at_AS,
    bank_derivative_UP_at_AS .axial 2 (by norm_num) hσ,co_actual_global_state hσ 0]
  exact co_finite_denominator 0

theorem bank_derivative_bank_ne_AS {σ : ℝ} {s : ℂ} (hs : s ∈ ExteriorJost.rayDampingDomain σ) :
    s ≠ -4 := by
  intro he
  subst s
  norm_num [ExteriorJost.rayDampingDomain,ExteriorJost.damping,ExteriorJost.speed,Complex.mul_re] at hs

theorem bank_derivative_W_eventually {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    bankDerivativeW σ =ᶠ[𝓝[ExteriorJost.rayDampingDomain σ] (-4:ℂ)]
      (fun s => ContinuedUP.fullW .axial 2 (by norm_num) σ s) := by
  filter_upwards [bank_derivative_UP_eventually .axial 2 (by norm_num) hσ 0,self_mem_nhdsWithin] with s hU hs
  rw [bankDerivativeW,bank_derivative_horizon_overlap 0 (bank_derivative_bank_ne_AS hs),hU,
    ContinuedUP.fullW_at .axial 2 (by norm_num) σ s 0]
  rfl

noncomputable def bankDerivativeNumerator (σ : ℝ) (X Y : ℝ) (s : ℂ) : ℂ :=
  (4-s)*((bankDerivativeHorizonState (min X Y) s).2+
    physicalDarbouxU 6 (min X Y)*(bankDerivativeHorizonState (min X Y) s).1)*
    (bankDerivativeUPState .polar 2 σ s (max X Y)).1/bankDerivativeW σ s

theorem bank_derivative_numerator_analytic {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X Y : ℝ) :
    AnalyticAt ℂ (bankDerivativeNumerator σ X Y) (-4) := by
  have hH := bank_derivative_horizon_analytic (min X Y)
  have hU := bank_derivative_UP_disk .polar 2 (by norm_num) hσ (max X Y) (-4) (by simp)
  have h0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hH
  have h1 := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hH
  have u0 := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hU
  apply (((analyticAt_const.sub analyticAt_id).mul (h1.add (analyticAt_const.mul h0))).mul u0).div
    (bank_derivative_W_analytic hσ)
  rw [bank_derivative_W_at_AS hσ]
  norm_num

theorem bank_derivative_numerator_eventually {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X Y : ℝ) :
    bankDerivativeNumerator σ X Y =ᶠ[𝓝[ExteriorJost.rayDampingDomain σ] (-4:ℂ)]
      (fun s => fullKernelNumerator σ s X Y) := by
  filter_upwards [bank_derivative_UP_eventually .polar 2 (by norm_num) hσ (max X Y),
    bank_derivative_W_eventually hσ,self_mem_nhdsWithin] with s hU hW hs
  have hne := bank_derivative_bank_ne_AS hs
  rw [bankDerivativeNumerator,bank_derivative_horizon_overlap (min X Y) hne,hU,hW,
    fullKernelNumerator,if_neg hne]
  rfl

theorem bank_derivative_numerator_at_AS {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X Y : ℝ) :
    bankDerivativeNumerator σ X Y (-4) = 8*fullKernelZResidue X Y := by
  letI : NeBot (𝓝[ExteriorJost.rayDampingDomain σ] (-4:ℂ)) :=
    ExteriorJost.strict_boundary_filter_neBot hσ (by rw [(co_as_damping hσ).1])
  have hg := (bank_derivative_numerator_analytic hσ X Y).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=ExteriorJost.rayDampingDomain σ))
  have hh := hg.congr' (bank_derivative_numerator_eventually hσ X Y)
  exact tendsto_nhds_unique hh (full_kernel_numerator_limit hσ X Y)

noncomputable def bankDerivativeNumeratorFirst (σ : ℝ) (X Y : ℝ) : ℂ :=
  deriv (bankDerivativeNumerator σ X Y) (-4)

/-- This discharges the frozen FullKernel derivative premise for the
ACTUAL fullKernelNumerator, not a synthetic family or a requested derivative. -/
theorem bank_derivative_actual_numerator {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X Y : ℝ) :
    HasDerivWithinAt (fun s => fullKernelNumerator σ s X Y)
      (bankDerivativeNumeratorFirst σ X Y) (ExteriorJost.rayDampingDomain σ) (-4) := by
  apply (bank_derivative_numerator_analytic hσ X Y).differentiableAt.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq
    (bank_derivative_numerator_eventually hσ X Y).symm
  rw [full_kernel_numerator_center,bank_derivative_numerator_at_AS hσ X Y]

end RWZ
#print axioms RWZ.bank_derivative_actual_numerator
