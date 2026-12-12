import RWZ.LowFrequencyBranchFirstZeroBound

namespace RWZ.LowFrequencyBranchFirst.ZeroTail
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

noncomputable def mainDensity (A σ u : ℝ) : ℂ :=
  speed σ*lowFrequencyAmplitudeF (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))/
    (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))^2

theorem actual_main_continuous {A σ : ℝ} (hA : 0 < A) : Continuous (mainDensity A σ) := by
  let r := fun u : ℝ => exteriorAnalyticRho (exteriorRayPoint A 0 σ u)
  have hr (u : ℝ) : r u≠0 := exterior_slit_rho_ne_zero (exterior_analytic_inverse _ (Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ u).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA))).1
  have hc : Continuous r := Frequency.actual_ray_rho_continuous hA
  have hF : Continuous (fun u : ℝ => lowFrequencyAmplitudeF (r u)) :=
    continuous_const.sub (continuous_const.div hc hr)
  exact (continuous_const.mul hF).div (hc.pow 2) (fun u => pow_ne_zero _ (hr u))

theorem actual_main_derivative {A σ : ℝ} (hA : 0 < A) (u : ℝ) :
    HasDerivAt (fun a : ℝ => -(exteriorAnalyticRho (exteriorRayPoint A 0 σ a))⁻¹) (mainDensity A σ u) u := by
  have hZ : exteriorRayPoint A 0 σ u ∈ exteriorAnalyticDomain := Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ u).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA)
  have hr := exterior_slit_rho_ne_zero (exterior_analytic_inverse _ hZ).1
  have hc := ((low_frequency_amplitude_sheet_rho_derivative _ hZ).inv hr).neg
  apply (low_frequency_amplitude_vertical_comp_derivative A σ u hc).congr_deriv
  dsimp [mainDensity]
  ring

theorem actual_main_bound {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 ≤ u → ‖mainDensity A σ u‖ ≤ C/(1+u)^2 := by
  obtain ⟨CL,hCL,hlog⟩ := actual_log_density_bound hA hσ
  obtain ⟨c,C0,hc,_hC0,hgeom⟩ := spherical_sheet_actual_radial_comparable A hA
  refine ⟨CL/c,by positivity,?_⟩
  intro u hu
  let r := exteriorAnalyticRho (exteriorRayPoint A 0 σ u)
  have him : |(exteriorRayPoint A 0 σ u).im|=u := by
    rcases hσ with rfl|rfl <;> simp [exteriorRayPoint,abs_of_nonneg hu]
  have hl : c*(1+u) ≤ ‖r‖ := by
    simpa only [him] using (hgeom (exteriorRayPoint A 0 σ u) (by simp [exterior_ray_re])).1
  have hr : r≠0 := norm_pos_iff.mp ((by positivity : 0 < c*(1+u)).trans_le hl)
  have heq : mainDensity A σ u=(speed σ*lowFrequencyAmplitudeF r/r)/r := by
    change speed σ*lowFrequencyAmplitudeF r/r^2=_
    simp only [pow_two,div_div]
  rw [heq,norm_div]
  calc
    _ ≤ (CL/(1+u))/(c*(1+u)) := div_le_div₀ (by positivity) (hlog u hu) (by positivity) hl
    _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow];ring

theorem actual_reciprocal_limit {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun u : ℝ => (exteriorAnalyticRho (exteriorRayPoint A 0 σ u))⁻¹) atTop (𝓝 0) := by
  obtain ⟨c,C0,hc,_hC0,hgeom⟩ := spherical_sheet_actual_radial_comparable A hA
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hb : ∀ᶠ u : ℝ in atTop,
      0 ≤ ‖(exteriorAnalyticRho (exteriorRayPoint A 0 σ u))⁻¹‖ ∧
      ‖(exteriorAnalyticRho (exteriorRayPoint A 0 σ u))⁻¹‖ ≤ (1/c)/(1+u) := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    have him : |(exteriorRayPoint A 0 σ u).im|=u := by
      rcases hσ with rfl|rfl <;> simp [exteriorRayPoint,abs_of_nonneg hu]
    have hl : c*(1+u) ≤ ‖exteriorAnalyticRho (exteriorRayPoint A 0 σ u)‖ := by
      simpa only [him] using (hgeom (exteriorRayPoint A 0 σ u) (by simp [exterior_ray_re])).1
    refine ⟨norm_nonneg _,?_⟩
    rw [norm_inv]
    calc
      _ ≤ (c*(1+u))⁻¹ := inv_anti₀ (by positivity) hl
      _ = _ := by simp only [one_div,mul_inv_rev,div_eq_mul_inv];ring
  have hi := (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (1:ℝ) tendsto_id)).const_mul (1/c)
  exact squeeze_zero' (hb.mono (fun _ h => h.1)) (hb.mono (fun _ h => h.2)) (by simpa only [mul_zero,div_eq_mul_inv] using hi)

/-- Genuine ordinary tail of the actual radial derivative; its sign is
+1/r_T. This is the double-pole term needed for the zero-tail cancellation. -/
theorem actual_main_integral {A σ T : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (hT : 0 ≤ T) :
    IntegrableOn (mainDensity A σ) (Ioi T) ∧
      (∫ u : ℝ in Ioi T,mainDensity A σ u)=1/exteriorAnalyticRho (exteriorRayPoint A 0 σ T) := by
  obtain ⟨C,hC,hbound⟩ := actual_main_bound hA hσ
  have hw : IntegrableOn (fun u : ℝ => C/(1+u)^2) (Ioi T) := by
    simpa only [mul_one_div] using (inverse_square_tail hT).1.const_mul C
  have hi : IntegrableOn (mainDensity A σ) (Ioi T) := hw.mono'
    (actual_main_continuous hA).aestronglyMeasurable.restrict (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact hbound u (hT.trans hu.le))
  refine ⟨hi,?_⟩
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ => actual_main_derivative hA u)
    hi ((actual_reciprocal_limit hA hσ).neg)
  simpa only [neg_zero,zero_sub,neg_neg,one_div] using hh

end RWZ.LowFrequencyBranchFirst.ZeroTail
