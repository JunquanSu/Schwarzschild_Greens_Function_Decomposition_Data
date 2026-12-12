import RWZ.LowFrequencyAmplitudeVerticalIdentification

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology Interval

theorem low_frequency_amplitude_sheet_frequency_continuous (ell : ℕ) (Z : ℂ) :
    Continuous (fun s => lowFrequencyAmplitudeSheetReference ell s Z) := by
  unfold lowFrequencyAmplitudeSheetReference lowFrequencyAmplitudeEnvelope
  exact ((continuous_neg.mul continuous_const).cexp).mul
    (((lowFrequencyAmplitudeComplexPolynomial ell).continuous.comp
      (continuous_id.mul continuous_const)).div_const _)

theorem low_frequency_amplitude_vertical_M_frequency_continuous (ell : ℕ) (A σ t : ℝ) :
    Continuous (fun ν => lowFrequencyAmplitudeVerticalM ell ν A σ t) := by
  exact (low_frequency_amplitude_sheet_frequency_continuous ell (exteriorRayPoint A 0 σ t)).comp
    Complex.continuous_ofReal.neg

theorem low_frequency_amplitude_vertical_M_zero_nonzero (ell : ℕ) {A σ : ℝ}
    (hA : 0 < A) (t : ℝ) : lowFrequencyAmplitudeVerticalM ell 0 A σ t ≠ 0 := by
  have hz : exteriorRayPoint A 0 σ t ∈ exteriorAnalyticDomain := Or.inl (by
    change 0 < (exteriorRayPoint A 0 σ t).re
    simpa only [exterior_ray_re,zero_mul,add_zero] using hA)
  change lowFrequencyAmplitudeSheetReference ell (-(0:ℂ)) (exteriorRayPoint A 0 σ t) ≠ 0
  simp only [neg_zero]
  apply low_frequency_amplitude_sheet_reference_ne_zero ell 0 _ hz
  simpa only [zero_mul,low_frequency_amplitude_complex_zero] using
    (show lowFrequencyActualUPConstant ell ≠ 0 by
      unfold lowFrequencyActualUPConstant
      exact_mod_cast (Nat.doubleFactorial_pos (2*ell-1)).ne')

theorem low_frequency_amplitude_vertical_R_frequency_continuousAt_zero (ell : ℕ) (A σ t : ℝ) :
    ContinuousAt (fun ν => lowFrequencyAmplitudeVerticalR ell ν A σ t) 0 := by
  let r := exteriorAnalyticRho (exteriorRayPoint A 0 σ t)
  have hQ : (lowFrequencyAmplitudeComplexPolynomial ell).eval (-(0:ℂ)*r) ≠ 0 := by
    simpa only [neg_zero,zero_mul,low_frequency_amplitude_complex_zero] using
      (show lowFrequencyActualUPConstant ell ≠ 0 by
        unfold lowFrequencyActualUPConstant
        exact_mod_cast (Nat.doubleFactorial_pos (2*ell-1)).ne')
  have harg : Continuous (fun ν : ℝ => -(ν:ℂ)*r) := Complex.continuous_ofReal.neg.mul continuous_const
  have hP : ContinuousAt (fun ν : ℝ =>
      ((lowFrequencyAmplitudeResidualPolynomial ell).map (algebraMap ℝ ℂ)).eval (-(ν:ℂ)*r)) 0 :=
    (((lowFrequencyAmplitudeResidualPolynomial ell).map (algebraMap ℝ ℂ)).continuous.comp harg).continuousAt
  have hQc : ContinuousAt (fun ν : ℝ => (lowFrequencyAmplitudeComplexPolynomial ell).eval (-(ν:ℂ)*r)) 0 :=
    ((lowFrequencyAmplitudeComplexPolynomial ell).continuous.comp harg).continuousAt
  exact continuousAt_const.mul (continuousAt_const.mul (hP.div hQc hQ))

/-- Pointwise convergence of the TRUE reduction-of-order kernel on the
actual complex vertical sheet. Its value at frequency zero is a reference
operator, not an assigned value for the singular physical UP family. -/
theorem low_frequency_amplitude_actual_vertical_kernel_tendsto (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    Tendsto (fun ν => lowFrequencyAmplitudeVerticalKernel ell ν A σ t u) (𝓝[>] 0)
      (𝓝 (lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u)) := by
  by_cases hut : u ≤ t
  · simp only [low_frequency_amplitude_vertical_kernel_zero ell _ A σ hut]
    exact tendsto_const_nhds
  · have htu := le_of_not_ge hut
    obtain ⟨C,hC,hRatio⟩ := low_frequency_amplitude_actual_vertical_reference_ratio ell A hA
    have hm := low_frequency_amplitude_vertical_M_continuous ell (A:=A) (σ:=σ) (ν:=0) hA
    have hmeas : ∀ᶠ ν : ℝ in 𝓝[>] 0,
        AEStronglyMeasurable (fun v => (lowFrequencyAmplitudeVerticalM ell ν A σ u/
          lowFrequencyAmplitudeVerticalM ell ν A σ v)^2) (volume.restrict (Ι t u)) := by
      filter_upwards [low_frequency_amplitude_actual_vertical_system ell hell hA hσ] with ν hsys
      exact ((continuous_const.div (low_frequency_amplitude_vertical_M_continuous ell ν hA)
        (fun v => (hsys v).1)).pow 2).aestronglyMeasurable.restrict
    have hbound : ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ᵐ v : ℝ ∂volume,
        v ∈ Ι t u → ‖(lowFrequencyAmplitudeVerticalM ell ν A σ u/
          lowFrequencyAmplitudeVerticalM ell ν A σ v)^2‖ ≤ C^2 := by
      filter_upwards [hRatio] with ν hν
      exact Eventually.of_forall (fun v hv => by
        rw [uIoc_of_le htu] at hv
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hν σ hσ v u (ht.trans hv.1.le) hv.2) 2)
    have hlim : ∀ᵐ v : ℝ ∂volume, v ∈ Ι t u →
        Tendsto (fun ν => (lowFrequencyAmplitudeVerticalM ell ν A σ u/
          lowFrequencyAmplitudeVerticalM ell ν A σ v)^2) (𝓝[>] 0)
          (𝓝 ((lowFrequencyAmplitudeVerticalM ell 0 A σ u/lowFrequencyAmplitudeVerticalM ell 0 A σ v)^2)) := by
      exact Eventually.of_forall (fun v _ =>
        (((low_frequency_amplitude_vertical_M_frequency_continuous ell A σ u).continuousAt.tendsto.div
          (low_frequency_amplitude_vertical_M_frequency_continuous ell A σ v).continuousAt.tendsto
          (low_frequency_amplitude_vertical_M_zero_nonzero ell hA v)).pow 2).mono_left nhdsWithin_le_nhds)
    simpa only [lowFrequencyAmplitudeVerticalKernel,max_eq_right htu] using
      (intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C^2)
        hmeas hbound (intervalIntegrable_const) hlim)

theorem low_frequency_amplitude_actual_vertical_interaction_tendsto (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) (X u : ℝ) :
    Tendsto (fun ν => lowFrequencyAmplitudeVerticalInteraction ell ν A σ X u) (𝓝[>] 0)
      (𝓝 (lowFrequencyAmplitudeVerticalInteraction ell 0 A σ X u)) := by
  exact (low_frequency_amplitude_actual_vertical_kernel_tendsto ell hell hA hσ (le_max_right _ _) (-u)).neg.mul
    ((low_frequency_amplitude_vertical_R_frequency_continuousAt_zero ell A σ (-u)).tendsto.mono_left nhdsWithin_le_nhds)

end RWZ
