import RWZ.LowFrequencyAmplitudeVerticalTerminal

namespace RWZ
open Set Filter ExteriorJost MeasureTheory intervalIntegral
open scoped Topology

theorem low_frequency_amplitude_actual_vertical_kernel_continuous (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ t : ℝ,
      Continuous (lowFrequencyAmplitudeVerticalKernel ell ν A σ t) := by
  filter_upwards [low_frequency_amplitude_actual_vertical_primitive_derivative ell hell hA hσ,
    low_frequency_amplitude_actual_vertical_kernel_primitive ell hell hA hσ]
    with ν hP hK t
  have hcP : Continuous (lowFrequencyAmplitudeVerticalPrimitive ell ν A σ) :=
    continuous_iff_continuousAt.mpr (fun u => (hP u).continuousAt)
  have hc : Continuous (fun u : ℝ => (lowFrequencyAmplitudeVerticalM ell ν A σ u)^2*
      (lowFrequencyAmplitudeVerticalPrimitive ell ν A σ (max t u)-
        lowFrequencyAmplitudeVerticalPrimitive ell ν A σ t)) :=
    ((low_frequency_amplitude_vertical_M_continuous ell ν hA).pow 2).mul
    ((hcP.comp (continuous_const.max continuous_id)).sub continuous_const)
  exact hc.congr (fun u => (hK t u).symm)

theorem low_frequency_amplitude_actual_vertical_comparison_integrable (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ t : ℝ, 0 ≤ t →
      IntegrableOn (fun u => lowFrequencyAmplitudeVerticalKernel ell ν A σ t u*
        lowFrequencyAmplitudeVerticalR ell ν A σ u*lowFrequencyAmplitudeVerticalE ell ν A σ u) (Ioi t) := by
  obtain ⟨K,hK,he⟩ := low_frequency_amplitude_vertical_actual_kernel_bound ell A hA
  filter_upwards [he,low_frequency_amplitude_actual_vertical_moment_integrable ell hell hA hσ,
    low_frequency_amplitude_actual_vertical_bounds ell hell hA hσ,
    low_frequency_amplitude_actual_vertical_regular ell hell hA hσ,
    low_frequency_amplitude_actual_vertical_kernel_continuous ell hell hA hσ]
    with ν hk hmi hb hreg hkc t ht
  obtain ⟨CE,CM,hCE,hCM,hEb,hMb⟩ := hb
  have hi : IntegrableOn (fun u => (K*CE)*(u*‖lowFrequencyAmplitudeVerticalR ell ν A σ u‖)) (Ioi t) :=
    (hmi.mono_set (Ioi_subset_Ioi ht)).const_mul (K*CE)
  apply hi.mono' (((hkc t).mul hreg.2.2.1).mul hreg.1).aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have htu : t ≤ u := (show t < u from hu).le
  have hu0 := ht.trans htu
  have hkb := hk σ hσ t u ht
  rw [max_eq_left (sub_nonneg.mpr htu)] at hkb
  have hut : 0 ≤ u-t := sub_nonneg.mpr htu
  rw [norm_mul,norm_mul]
  calc
    _ ≤ (K*(u-t))*‖lowFrequencyAmplitudeVerticalR ell ν A σ u‖*CE :=
      mul_le_mul (mul_le_mul_of_nonneg_right hkb (norm_nonneg _)) (hEb u hu0)
        (norm_nonneg _) (by positivity)
    _ ≤ (K*CE)*(u*‖lowFrequencyAmplitudeVerticalR ell ν A σ u‖) := by
      nlinarith [mul_le_mul_of_nonneg_left (show u-t ≤ u by linarith)
        (show 0 ≤ K*CE*‖lowFrequencyAmplitudeVerticalR ell ν A σ u‖ by positivity)]

/-- The SAME physical NIA Jost ratio satisfies the outgoing Volterra equation
on both actual vertical banks. Actual unit rows, flux cancellation and the
terminal first-moment tail are derived, rather than supplied as premises. -/
theorem low_frequency_amplitude_actual_vertical_volterra_equation (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ t : ℝ, 0 ≤ t →
      lowFrequencyAmplitudeVerticalE ell ν A σ t = 1-
        ∫ u in Ioi t, lowFrequencyAmplitudeVerticalKernel ell ν A σ t u*
          lowFrequencyAmplitudeVerticalR ell ν A σ u*lowFrequencyAmplitudeVerticalE ell ν A σ u := by
  filter_upwards [self_mem_nhdsWithin,
    low_frequency_amplitude_actual_vertical_comparison_integrable ell hell hA hσ,
    low_frequency_amplitude_actual_vertical_terminal_zero ell hell hA hσ,
    low_frequency_amplitude_actual_vertical_finite_identity ell hell hA hσ]
    with ν hν hi ht hf t ht0
  have hu := low_frequency_amplitude_actual_vertical_E_unit ell hell hA hσ hν
  have hL := (hu.sub (ht t ht0)).sub_const (lowFrequencyAmplitudeVerticalE ell ν A σ t)
  simp only [sub_zero] at hL
  have he : (fun B => lowFrequencyAmplitudeVerticalE ell ν A σ B-
      lowFrequencyAmplitudeVerticalG ell ν A σ B*
        (lowFrequencyAmplitudeVerticalPrimitive ell ν A σ B-lowFrequencyAmplitudeVerticalPrimitive ell ν A σ t)-
      lowFrequencyAmplitudeVerticalE ell ν A σ t) =ᶠ[atTop]
      (fun B => ∫ u in t..B, lowFrequencyAmplitudeVerticalKernel ell ν A σ t u*
        lowFrequencyAmplitudeVerticalR ell ν A σ u*lowFrequencyAmplitudeVerticalE ell ν A σ u) := by
    filter_upwards [eventually_ge_atTop t] with B htB
    exact hf t B htB
  have hR := intervalIntegral_tendsto_integral_Ioi t (hi t ht0) tendsto_id
  have hEq := tendsto_nhds_unique (hL.congr' he) hR
  linear_combination -hEq

end RWZ
