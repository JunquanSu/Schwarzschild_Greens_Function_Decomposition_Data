import RWZ.LowFrequencyBranchFirstResponseJump

namespace RWZ.LowFrequencyBranchFirst.Physical
open Set Filter ExteriorJost
open scoped Topology

noncomputable def anchorLeading (ell : ℕ) (A : ℝ) : ℂ :=
  lowFrequencyActualUPConstant ell*(staticInfinityMode .axial ell A:ℂ)

theorem actual_anchor_wave_dictionary (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0,
      (-(ν:ℂ))^ell*ContinuedUP.value .axial ell σ (-(ν:ℂ)) A=
        lowFrequencyAmplitudeSheetReference ell (-(ν:ℂ)) (A:ℂ)*lowFrequencyAmplitudeVerticalE ell ν A σ 0 := by
  filter_upwards [self_mem_nhdsWithin,low_frequency_amplitude_actual_nia_frame ell hell hσ hA] with ν hν hframe
  change 0<ν at hν
  have hs : -(ν:ℂ)≠0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν.ne')
  have hd : 0≤(damping (-(ν:ℂ)) σ).re := by simp [damping,speed,Complex.mul_re]
  have hstate := ContinuedUP.state_eq_spatial .axial ell hell hσ hs hd hA
  have hv := congrArg Prod.fst hstate
  change ContinuedUP.value .axial ell σ (-(ν:ℂ)) A=spatialJost .axial ell σ (-(ν:ℂ)) (A:ℂ) at hv
  have hM := (hframe (A:ℂ) (by simp)).1
  simp only [lowFrequencyAmplitudeVerticalE,lowFrequencyAmplitudeSheetActualRatio,
    exteriorRayPoint,zero_mul,mul_zero,add_zero,Complex.ofReal_zero]
  rw [hv,mul_div_cancel₀ _ hM]

theorem actual_reference_anchor_limit (ell : ℕ) (hell : 2≤ell) {A : ℝ} (hA : 0<A) :
    Tendsto (fun ν : ℝ => lowFrequencyAmplitudeSheetReference ell (-(ν:ℂ)) (A:ℂ))
      (𝓝[>] 0) (𝓝 (lowFrequencyAmplitudeSheetReference ell 0 (A:ℂ))) := by
  have hZ : (A:ℂ)∈exteriorAnalyticDomain := Or.inl hA
  have h := (low_frequency_amplitude_actual_sheet_reference_first_jet ell (by omega) (A:ℂ) hZ).continuousAt.tendsto
  have hn : Tendsto (fun ν : ℝ => -(ν:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero] using Response.frequency_complex_small.neg
  simpa only [Function.comp_def] using h.comp hn

theorem actual_anchor_leading_dictionary (ell : ℕ) (hell : 2≤ell) {A : ℝ} (hA : 0<A) :
    lowFrequencyAmplitudeSheetReference ell 0 (A:ℂ)*Response.zeroAnchor ell A=anchorLeading ell A := by
  have hr := exterior_slit_rho_ne_zero (exterior_analytic_inverse (A:ℂ) (Or.inl hA)).1
  rw [zero_reference]
  unfold Response.zeroAnchor Forcing.commonZeroRatio anchorLeading
  rw [(StaticInfinityComplex.actual_real_rows ell hell hA).1]
  field_simp [hr]
  ring

noncomputable def scaledJump (ell : ℕ) (ν A : ℝ) : ℂ :=
  (-(ν:ℂ))^ell*(ContinuedUP.value .axial ell 1 (-(ν:ℂ)) A-
    ContinuedUP.value .axial ell (-1) (-(ν:ℂ)) A)/(ν:ℂ)

/-- First-order jump of the genuine normalized physical UP banks.
The entire frequency reference is the SAME on both banks at the anchor;
its value, not an assumed Coulomb phase, transports the proved actual
ratio first correction to the physical object. -/
theorem actual_scaled_up_jump_first (ell : ℕ) (hell : 2≤ell) {A : ℝ} (hA : 0<A) :
    Tendsto (fun ν : ℝ => scaledJump ell ν A) (𝓝[>] 0)
      (𝓝 (2*Complex.I*(Real.pi:ℂ)*anchorLeading ell A)) := by
  have h := (actual_reference_anchor_limit ell hell hA).mul (Response.actual_ratio_jump_first ell hell hA)
  have hconst : lowFrequencyAmplitudeSheetReference ell 0 (A:ℂ)*
      (2*Complex.I*(Real.pi:ℂ)*Response.zeroAnchor ell A)=2*Complex.I*(Real.pi:ℂ)*anchorLeading ell A := by
    rw [←actual_anchor_leading_dictionary ell hell hA]
    ring
  rw [hconst] at h
  apply h.congr'
  filter_upwards [actual_anchor_wave_dictionary ell hell hA (Or.inl rfl),
    actual_anchor_wave_dictionary ell hell hA (Or.inr rfl)] with ν hp hm
  unfold scaledJump
  rw [mul_sub,hp,hm]
  ring

end RWZ.LowFrequencyBranchFirst.Physical
