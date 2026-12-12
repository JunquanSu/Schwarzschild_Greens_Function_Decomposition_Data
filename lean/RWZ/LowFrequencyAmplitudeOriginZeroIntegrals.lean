import RWZ.LowFrequencyAmplitudeOriginZero

namespace RWZ
open Set Filter ExteriorJost MeasureTheory intervalIntegral
open scoped Topology

theorem low_frequency_amplitude_zero_density_continuous (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    Continuous (lowFrequencyAmplitudeVerticalZeroDensity ell A σ) :=
  ((low_frequency_amplitude_vertical_zero_R_continuous ell hA).mul
    ((low_frequency_amplitude_vertical_M_continuous ell 0 hA).pow 2)).mul
      (low_frequency_amplitude_zero_ratio_continuous ell hell hA hσ)

theorem low_frequency_amplitude_zero_density_integrable (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    IntegrableOn (lowFrequencyAmplitudeVerticalZeroDensity ell A σ) (Ioi 0) := by
  obtain ⟨C,hC,he⟩ := low_frequency_amplitude_actual_vertical_density_majorant ell hell hA hσ
  have hc := low_frequency_amplitude_zero_density_continuous ell hell hA hσ
  have hi : IntegrableOn (fun u : ℝ => C/(1+u)^2) (Ioi 0) := by
    simpa only [mul_one_div] using spherical_sheet_weight_integral.1.const_mul C
  apply hi.mono' hc.aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  apply le_of_tendsto (low_frequency_amplitude_actual_vertical_density_tendsto ell hell hA hσ hu.le).norm
  filter_upwards [he] with ν hν
  exact hν u hu.le

theorem low_frequency_amplitude_zero_primitive_density_integrable (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) :
    IntegrableOn (fun u => lowFrequencyAmplitudeVerticalPrimitive ell 0 A σ u*
      lowFrequencyAmplitudeVerticalZeroDensity ell A σ u) (Ioi 0) := by
  obtain ⟨C,hC,K,hK⟩ := low_frequency_amplitude_zero_ordered_kernel ell hell hA hσ
  have hw := low_frequency_amplitude_vertical_weight_integrable C
  have hc := low_frequency_amplitude_vertical_weight_continuous C
  let g := lowFrequencyAmplitudeOrderedEnvelope K.kernel
  have hgc : Continuous g := low_frequency_amplitude_ordered_envelope_continuous K hw hc
  have hb (u : ℝ) : ‖g u‖ ≤ Real.exp (mass (lowFrequencyAmplitudeVerticalWeight C)) :=
    low_frequency_amplitude_ordered_envelope_bound K hw hc u
  have hi := (low_frequency_amplitude_ordered_operator K hw hgc (Real.exp_pos _).le hb).1 0 |>.1
  have hn := (Measure.measurePreserving_neg (volume:Measure ℝ)).integrable_comp hi.aestronglyMeasurable |>.2 hi
  apply hn.neg.integrableOn.congr_fun _ measurableSet_Ioi
  intro u hu
  have hker := low_frequency_amplitude_vertical_zero_kernel_primitive ell (σ:=σ) hA 0 u
  rw [max_eq_right hu.le] at hker
  have hp0 : lowFrequencyAmplitudeVerticalPrimitive ell 0 A σ 0=0 := by
    simp [lowFrequencyAmplitudeVerticalPrimitive]
  rw [hp0,sub_zero] at hker
  dsimp only [Function.comp_apply,Pi.neg_apply,g]
  rw [hK]
  dsimp only [lowFrequencyAmplitudeVerticalInteraction]
  simp only [neg_zero,max_self,neg_neg,neg_mul]
  rw [hker]
  dsimp [lowFrequencyAmplitudeVerticalZeroDensity,lowFrequencyAmplitudeVerticalZeroRatio]
  ring

theorem low_frequency_amplitude_continuous_tail_integrable {f : ℝ → ℂ}
    (hc : Continuous f) (hi : IntegrableOn f (Ioi 0)) (x : ℝ) : IntegrableOn f (Ioi x) := by
  by_cases hx : 0 ≤ x
  · exact hi.mono_set (Ioi_subset_Ioi hx)
  · have hcompact : IntegrableOn f (Ioc x 0) := hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    apply (hcompact.union hi).mono_set
    intro u hu
    by_cases hu0 : u ≤ 0
    · exact Or.inl ⟨hu,hu0⟩
    · exact Or.inr (lt_of_not_ge hu0)

theorem low_frequency_amplitude_continuous_tail_identity {f : ℝ → ℂ}
    (hc : Continuous f) (hi : IntegrableOn f (Ioi 0)) (x : ℝ) :
    (∫ u in Ioi x,f u)=(∫ u in Ioi (0:ℝ),f u)-∫ u in (0:ℝ)..x,f u := by
  have ha := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
  have hb := (intervalIntegral_tendsto_integral_Ioi x
    (low_frequency_amplitude_continuous_tail_integrable hc hi x) tendsto_id).const_add (∫ u in (0:ℝ)..x,f u)
  have he : (fun b => (∫ u in (0:ℝ)..x,f u)+∫ u in x..b,f u) =
      (fun b => ∫ u in (0:ℝ)..b,f u) := by
    funext b
    exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 x) (hc.intervalIntegrable x b)
  simp only [id_eq] at ha hb
  rw [he] at hb
  have hh := tendsto_nhds_unique ha hb
  linear_combination -hh

theorem low_frequency_amplitude_continuous_tail_derivative {f : ℝ → ℂ}
    (hc : Continuous f) (hi : IntegrableOn f (Ioi 0)) (x : ℝ) :
    HasDerivAt (fun y => ∫ u in Ioi y,f u) (-f x) x := by
  have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_sub (∫ u in Ioi (0:ℝ),f u)
  convert hd using 1
  funext y
  exact low_frequency_amplitude_continuous_tail_identity hc hi y

end RWZ
