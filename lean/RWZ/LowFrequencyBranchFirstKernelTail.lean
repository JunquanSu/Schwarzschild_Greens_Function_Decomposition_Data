import RWZ.LowFrequencyBranchFirstKernelBound

namespace RWZ.LowFrequencyBranchFirst.Frequency
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

/-- Explicit expression PROVED equal to the frequency jet of the SAME
finite true kernel on u>=t. It is not a new physical solution. -/
noncomputable def actualKernelFirst (ell : ℕ) (A σ t u : ℝ) : ℂ :=
  -(2/(exteriorAnalyticRho (exteriorRayPoint A 0 σ u))^(2*ell))*
    ∫ a in t..u,(radialPrimitive (2*ell) (exteriorAnalyticRho (exteriorRayPoint A 0 σ a))-
      radialPrimitive (2*ell) (exteriorAnalyticRho (exteriorRayPoint A 0 σ t)))/
        exteriorAnalyticRho (exteriorRayPoint A 0 σ a)

theorem actual_kernel_first_eq_deriv (ell : ℕ) (hell : 2 ≤ ell) {A σ : ℝ}
    (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (t u : ℝ) (htu : t ≤ u) :
    actualKernelFirst ell A σ t u = deriv (fun s : ℂ => finiteKernel ell s A σ t u) 0 :=
  (actual_kernel_jet_parts ell hell hA hσ t u htu).symm

theorem actual_kernel_first_continuous (ell : ℕ) {A σ : ℝ} (hA : 0 < A) (t : ℝ) :
    Continuous (actualKernelFirst ell A σ t) := by
  let r := fun a : ℝ => exteriorAnalyticRho (exteriorRayPoint A 0 σ a)
  have hZ (a : ℝ) : exteriorRayPoint A 0 σ a ∈ exteriorAnalyticDomain := Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ a).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA)
  have hr (a : ℝ) : r a ≠ 0 := exterior_slit_rho_ne_zero (exterior_analytic_inverse _ (hZ a)).1
  have hc : Continuous r := actual_ray_rho_continuous hA
  have hB : Continuous (fun a : ℝ => radialPrimitive (2*ell) (r a)) :=
    continuous_iff_continuousAt.mpr (fun a =>
      (low_frequency_amplitude_vertical_comp_derivative A σ a
        (actual_primitive_spatial_derivative ell (hZ a))).continuousAt)
  have hF : Continuous (fun a : ℝ => (radialPrimitive (2*ell) (r a)-radialPrimitive (2*ell) (r t))/r a) :=
    (hB.sub continuous_const).div hc hr
  have hI : Continuous (fun u : ℝ => ∫ a in t..u,
      (radialPrimitive (2*ell) (r a)-radialPrimitive (2*ell) (r t))/r a) :=
    continuous_primitive (fun a b => hF.intervalIntegrable a b) t
  exact ((continuous_const.div (hc.pow (2*ell)) (fun a => pow_ne_zero _ (hr a))).neg).mul hI

theorem actual_zero_residual_bound (ell : ℕ) {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∃ D : ℝ, 0 < D ∧ ∀ u : ℝ, 0 ≤ u →
      ‖lowFrequencyAmplitudeVerticalR ell 0 A σ u‖ ≤ D/(1+u)^3 := by
  obtain ⟨D,hD,he⟩ := low_frequency_amplitude_actual_vertical_residual_bound ell hA hσ
  refine ⟨D,hD,?_⟩
  intro u hu
  apply le_of_tendsto
    (((low_frequency_amplitude_vertical_R_frequency_continuousAt_zero ell A σ u).tendsto.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).norm)
  filter_upwards [he] with ν hν
  exact hν u hu

theorem actual_zero_ratio_uniform_bound (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 ≤ u → ‖lowFrequencyAmplitudeVerticalZeroRatio ell A σ u‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := actual_zero_ratio_tail_gain ell hell hA hσ
  refine ⟨C+1,by positivity,?_⟩
  intro u hu
  have hh := norm_sub_norm_le (lowFrequencyAmplitudeVerticalZeroRatio ell A σ u) (1:ℂ)
  have htail := hb u hu
  have hdiv : C/(1+u) ≤ C := div_le_self hC.le (by linarith)
  norm_num only [norm_one] at hh
  linarith

/-- Actual zero-kernel jet times the actual zero residual and actual
zero Jost ratio has an inverse-square majorant. This is the FORMAL zero
jet term only; uniform nonzero-frequency differences are not asserted. -/
theorem actual_kernel_jet_density_bound (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t u : ℝ, 0 ≤ t → t ≤ u →
      ‖actualKernelFirst ell A σ t u*lowFrequencyAmplitudeVerticalR ell 0 A σ u*
        lowFrequencyAmplitudeVerticalZeroRatio ell A σ u‖ ≤ C/(1+u)^2 := by
  obtain ⟨K,hK,hkernel⟩ := actual_kernel_jet_linear_bound ell hell hA hσ
  obtain ⟨D,hD,hres⟩ := actual_zero_residual_bound ell hA hσ
  obtain ⟨E,hE,hzero⟩ := actual_zero_ratio_uniform_bound ell hell hA hσ
  refine ⟨K*D*E,by positivity,?_⟩
  intro t u ht htu
  have hu : 0 ≤ u := ht.trans htu
  have hut : 0 ≤ u-t := sub_nonneg.mpr htu
  rw [actual_kernel_first_eq_deriv ell hell hA hσ t u htu,norm_mul,norm_mul]
  calc
    _ ≤ (K*(u-t))*(D/(1+u)^3)*E :=
      mul_le_mul (mul_le_mul (hkernel t u ht htu) (hres u hu) (norm_nonneg _) (by positivity))
        (hzero u hu) (norm_nonneg _) (by positivity)
    _ ≤ (K*(1+u))*(D/(1+u)^3)*E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith : u-t ≤ 1+u) hK.le) (by positivity)) hE.le
    _ = _ := by field_simp [show 1+u ≠ 0 by linarith]; ring

theorem actual_kernel_jet_density_integrable (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun u : ℝ => actualKernelFirst ell A σ t u*lowFrequencyAmplitudeVerticalR ell 0 A σ u*
      lowFrequencyAmplitudeVerticalZeroRatio ell A σ u) (Ioi t) := by
  obtain ⟨C,hC,hbound⟩ := actual_kernel_jet_density_bound ell hell hA hσ
  have hw : IntegrableOn (fun u : ℝ => C/(1+u)^2) (Ioi t) := by
    simpa only [mul_one_div] using (inverse_square_tail ht).1.const_mul C
  have hc : Continuous (fun u : ℝ => actualKernelFirst ell A σ t u*lowFrequencyAmplitudeVerticalR ell 0 A σ u*
      lowFrequencyAmplitudeVerticalZeroRatio ell A σ u) := (((actual_kernel_first_continuous ell hA t).mul
    (low_frequency_amplitude_vertical_zero_R_continuous ell hA)).mul
      (low_frequency_amplitude_zero_ratio_continuous ell hell hA hσ))
  apply hw.mono' hc.aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact hbound t u ht hu.le

end RWZ.LowFrequencyBranchFirst.Frequency
