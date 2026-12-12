import RWZ.LowFrequencyAmplitudeAngular

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

noncomputable def lowFrequencyAmplitudeAngularE (ell : ℕ) (s : ℂ) (A σ t : ℝ) : ℂ :=
  lowFrequencyAmplitudeSheetActualRatio ell σ s (exteriorRayPoint A 0 σ t)
noncomputable def lowFrequencyAmplitudeAngularG (ell : ℕ) (s : ℂ) (A σ t : ℝ) : ℂ :=
  speed σ*lowFrequencyAmplitudeSheetActualFlux ell σ s (exteriorRayPoint A 0 σ t)
noncomputable def lowFrequencyAmplitudeAngularM (ell : ℕ) (s : ℂ) (A σ t : ℝ) : ℂ :=
  lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ t)
noncomputable def lowFrequencyAmplitudeAngularR (ell : ℕ) (s : ℂ) (A σ t : ℝ) : ℂ :=
  (speed σ)^2*lowFrequencyAmplitudeSheetPerturbation ell s (exteriorRayPoint A 0 σ t)

/-- SAME actual selected Jost, both ordinary spatial rows, with both
tangent factors retained in its real-ray first-order system. -/
theorem low_frequency_amplitude_angular_actual_system (ell : ℕ) (hell : 2≤ell) (A : ℝ) (hA : 0<A) :
    ∃ κ : ℝ, 0<κ ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ s : ℂ, s.re= -ν → |s.im| ≤ κ*ν → ∀ σ : ℝ, (σ=1 ∨ σ= -1) →
        0 ≤ (damping s σ).re → ∀ t : ℝ,
          lowFrequencyAmplitudeAngularM ell s A σ t ≠ 0 ∧
          HasDerivAt (lowFrequencyAmplitudeAngularE ell s A σ)
            (lowFrequencyAmplitudeAngularG ell s A σ t/(lowFrequencyAmplitudeAngularM ell s A σ t)^2) t ∧
          HasDerivAt (lowFrequencyAmplitudeAngularG ell s A σ)
            (-lowFrequencyAmplitudeAngularR ell s A σ t*(lowFrequencyAmplitudeAngularM ell s A σ t)^2*
              lowFrequencyAmplitudeAngularE ell s A σ t) t := by
  obtain ⟨κ,c,hκ,hc,he⟩ := low_frequency_amplitude_angular_actual_polynomial_lower ell A
  refine ⟨κ,hκ,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with ν hν hν0 s hs him σ hσ hd t
  change 0<ν at hν0
  have hs0 : s ≠ 0 := by intro hz; have hr := congrArg Complex.re hz; simp only [Complex.zero_re,hs] at hr; linarith [hν0]
  have hZ : 0<(exteriorRayPoint A 0 σ t).re := by simpa [exterior_ray_re] using hA
  have hP : (lowFrequencyAmplitudeComplexPolynomial ell).eval
      (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ t)) ≠ 0 := norm_pos_iff.mp
    ((mul_pos hc (pow_pos (by positivity) ell)).trans_le (hν s hs him _ (Or.inl hZ) (by simp [exterior_ray_re])))
  refine ⟨low_frequency_amplitude_sheet_reference_ne_zero ell s _ (Or.inl hZ) hP,?_,?_⟩
  · have h := low_frequency_amplitude_vertical_comp_derivative A σ t
      (low_frequency_amplitude_sheet_actual_ratio_derivative ell hell hσ hZ hs0 hd hP)
    convert h using 1
    dsimp [lowFrequencyAmplitudeAngularE,lowFrequencyAmplitudeAngularG,lowFrequencyAmplitudeAngularM]
    ring
  · have h := (low_frequency_amplitude_vertical_comp_derivative A σ t
      (low_frequency_amplitude_sheet_actual_flux_derivative ell hell hσ hZ hs0 hd hP)).const_mul (speed σ)
    convert h using 1
    dsimp [lowFrequencyAmplitudeAngularR,lowFrequencyAmplitudeAngularM,lowFrequencyAmplitudeAngularE,
      lowFrequencyAmplitudeAngularG]
    ring

theorem low_frequency_amplitude_angular_actual_E_unit (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) {s : ℂ} (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) :
    Tendsto (lowFrequencyAmplitudeAngularE ell s A σ) atTop (𝓝 1) :=
  low_frequency_amplitude_actual_lateral_ratio_unit ell hell hA hσ hs hd

/-- A fixed-frequency bounded outgoing exponential on the TRUE vertical
ray; damping may vanish. This is not a frequency-uniform UP estimate. -/
theorem low_frequency_amplitude_angular_exponential_bound (s : ℂ) (A σ t : ℝ)
    (hd : 0 ≤ (damping s σ).re) (ht : 0≤t) :
    ‖Complex.exp (-s*exteriorRayPoint A 0 σ t)‖ ≤ Real.exp (-s.re*A) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simp only [damping,speed,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,zero_add,mul_one] at hd
  simp only [exteriorRayPoint,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.neg_re,
    Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,
    zero_mul,sub_zero,zero_add,add_zero,mul_one]
  simp only [add_zero,zero_sub] at hd
  nlinarith [mul_nonneg hd ht]

theorem low_frequency_amplitude_angular_actual_G_zero (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) {s : ℂ} (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) :
    Tendsto (lowFrequencyAmplitudeAngularG ell s A σ) atTop (𝓝 0) := by
  let F := fun t : ℝ => lowFrequencyAmplitudeSheetActualFlux ell σ s (exteriorRayPoint A 0 σ t)
  let e := fun t : ℝ => Complex.exp (-s*exteriorRayPoint A 0 σ t)
  let C := (Real.exp (-s.re*A))^2
  have hz := low_frequency_amplitude_vertical_actual_flux_normalized_zero ell hell hA hσ hs hd
  have hbound : ∀ᶠ t : ℝ in atTop, ‖F t‖ ≤ ‖F t/(e t)^2‖*C := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have hp := pow_le_pow_left₀ (norm_nonneg _) (low_frequency_amplitude_angular_exponential_bound s A σ t hd ht) 2
    calc
      _ = ‖F t/(e t)^2‖*‖e t‖^2 := by
        rw [norm_div,norm_pow,div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)))]
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  have hlim : Tendsto F atTop (𝓝 0) := squeeze_zero_norm' hbound (by
    simpa only [norm_zero,zero_mul] using hz.norm.mul_const C)
  simpa only [lowFrequencyAmplitudeAngularG,mul_zero] using hlim.const_mul (speed σ)

end RWZ
