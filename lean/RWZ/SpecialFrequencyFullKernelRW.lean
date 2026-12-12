import RWZ.SpecialFrequencyFullKernelHorizon

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology
set_option maxHeartbeats 1200000

theorem full_kernel_bank_le_punctured (σ : ℝ) :
    𝓝[rayDampingDomain σ] (-4:ℂ) ≤ 𝓝[≠] (-4:ℂ) := by
  apply nhdsWithin_mono
  intro s hs he
  subst s
  norm_num [rayDampingDomain,damping,speed,Complex.mul_re] at hs

theorem full_kernel_up_state_limit {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X : ℝ) :
    Tendsto (fun s => ContinuedUP.state .axial 2 σ s X)
      (𝓝[rayDampingDomain σ] (-4:ℂ)) (𝓝 (coRealU X,coRealPrime X)) := by
  rw [←co_actual_global_state hσ X]
  exact ContinuedUP.state_strict_boundary_limit .axial 2 (by norm_num) hσ
    (by norm_num) (by rw [(co_as_damping hσ).1]) X

/-- The actual frequency-dependent denominator has the selected nonzero
limit. This never evaluates raw incoming/fullW at the exceptional point. -/
theorem full_kernel_rw_W_limit {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    Tendsto (fun s => ContinuedUP.fullW .axial 2 (by norm_num) σ s)
      (𝓝[rayDampingDomain σ] (-4:ℂ)) (𝓝 ((700009:ℂ)/917504)) := by
  have hi := (full_kernel_rw_incoming_state_limit 0).mono_left (full_kernel_bank_le_punctured σ)
  have hu := full_kernel_up_state_limit hσ 0
  have hi0 := (continuous_fst.tendsto _).comp hi
  have hi1 := (continuous_snd.tendsto _).comp hi
  have hu0 := (continuous_fst.tendsto _).comp hu
  have hu1 := (continuous_snd.tendsto _).comp hu
  have ht := (hi0.mul hu1).sub (hi1.mul hu0)
  have hw := co_finite_denominator 0
  unfold wronskian at hw
  rw [←hw]
  convert ht using 1
  · funext s
    rw [ContinuedUP.fullW_at _ _ _ _ _ 0]
    dsimp [wronskian,ContinuedUP.value,ContinuedUP.first,Function.comp_def]
    ring
  · dsimp [wronskian]
    ring

noncomputable def fullKernelRWValue (X Y : ℝ) : ℂ :=
  chFiniteField 6 8 (min X Y)*coRealU (max X Y)/((700009:ℂ)/917504)

/-- WHOLE actual ContinuedUP.green limit, not a numerator/candidate test. -/
theorem full_kernel_rw_green_limit {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X Y : ℝ) :
    Tendsto (fun s => ContinuedUP.green .axial 2 (by norm_num) σ s X Y)
      (𝓝[rayDampingDomain σ] (-4:ℂ)) (𝓝 (fullKernelRWValue X Y)) := by
  have hi := (continuous_fst.tendsto _).comp
    ((full_kernel_rw_incoming_state_limit (min X Y)).mono_left (full_kernel_bank_le_punctured σ))
  have hu := (continuous_fst.tendsto _).comp (full_kernel_up_state_limit hσ (max X Y))
  have ht := (hi.mul hu).div (full_kernel_rw_W_limit hσ) (by norm_num : (700009:ℂ)/917504 ≠ 0)
  simpa only [ContinuedUP.green_quotient,fullKernelRWValue,ContinuedUP.value] using ht

theorem full_kernel_rw_common_formula (X Y : ℝ) :
    fullKernelRWValue X Y = (specialXi 6 (min X Y):ℂ)*(specialXi 6 (max X Y):ℂ)*
      (1+chSelected 6 8*(chIntegral 6 (min X Y):ℂ))*
      (1+coSelected*(chIntegral 6 (max X Y):ℂ))/(coSelected-chSelected 6 8) := by
  have hh := co_actual_finite_RW_quotient (Or.inl rfl) (min X Y) (max X Y)
  rw [co_actual_finite_bank_W (Or.inl rfl),
    show ContinuedUP.value .axial 2 1 (-4) (max X Y) = coRealU (max X Y) from
      congrArg Prod.fst (co_actual_global_state (Or.inl rfl) (max X Y))] at hh
  exact hh

/-- Two nonvacuous banks, every finite X,Y, same actual finite value. -/
theorem full_kernel_rw_both_banks (X Y : ℝ) :
    Tendsto (fun s => ContinuedUP.green .axial 2 (by norm_num) 1 s X Y)
      (𝓝[rayDampingDomain 1] (-4:ℂ)) (𝓝 (fullKernelRWValue X Y)) ∧
    Tendsto (fun s => ContinuedUP.green .axial 2 (by norm_num) (-1) s X Y)
      (𝓝[rayDampingDomain (-1)] (-4:ℂ)) (𝓝 (fullKernelRWValue X Y)) :=
  ⟨full_kernel_rw_green_limit (Or.inl rfl) X Y,full_kernel_rw_green_limit (Or.inr rfl) X Y⟩

end RWZ
#print axioms RWZ.full_kernel_rw_both_banks
