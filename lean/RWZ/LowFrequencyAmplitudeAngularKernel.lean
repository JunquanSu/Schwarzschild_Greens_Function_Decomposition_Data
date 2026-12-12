import RWZ.LowFrequencyAmplitudeAngularReference
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace RWZ
open Set Filter Complex ExteriorJost MeasureTheory intervalIntegral
open scoped Topology

noncomputable def lowFrequencyAmplitudeAngularKernel (ell : ℕ) (s : ℂ) (A σ t u : ℝ) : ℂ :=
  ∫ v in t..max t u,
    (lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ u)/
      lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ v))^2

noncomputable def lowFrequencyAmplitudeAngularPathKernel (ell : ℕ) (s : ℂ) (A σ t u : ℝ) : ℂ :=
  (speed σ)^2*lowFrequencyAmplitudeAngularKernel ell s A σ t u

theorem low_frequency_amplitude_angular_path_kernel (ell : ℕ) (s : ℂ) (A t u : ℝ)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    lowFrequencyAmplitudeAngularPathKernel ell s A σ t u= -lowFrequencyAmplitudeAngularKernel ell s A σ t u := by
  rcases hσ with rfl|rfl <;> simp [lowFrequencyAmplitudeAngularPathKernel,speed,mul_pow]

/-- Exact TRUE reduction-of-order reference kernel. It does not replace
the second solution by M(-s), whose corrected residual would differ. -/
theorem low_frequency_amplitude_angular_kernel_primitive (ell : ℕ) (s : ℂ) (A σ t u : ℝ) :
    lowFrequencyAmplitudeAngularKernel ell s A σ t u=
      (lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ u))^2*
        ∫ v in t..max t u, (lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ v))⁻¹^2 := by
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v hv
  simp only [div_pow,div_eq_mul_inv,inv_pow,mul_pow]

theorem low_frequency_amplitude_angular_reference_vertical_continuous (ell : ℕ) (s : ℂ)
    (A σ : ℝ) (hA : 0<A) :
    Continuous (fun t : ℝ => lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hZ : exteriorRayPoint A 0 σ t ∈ exteriorAnalyticDomain := Or.inl (by
    simpa [exteriorRightHalfPlane,exterior_ray_re] using hA)
  exact (low_frequency_amplitude_sheet_reference_derivative ell s _ hZ).continuousAt.comp
    (show ContinuousAt (fun t : ℝ => exteriorRayPoint A 0 σ t) t by unfold exteriorRayPoint; fun_prop)

/-- Genuine finite-cutoff Bochner integrability on the entire actual
complex cone. Polynomial/reference nonzero is derived, not a premise. -/
theorem low_frequency_amplitude_angular_actual_kernel_integrable (ell : ℕ) (A : ℝ) (hA : 0<A) :
    ∃ κ : ℝ, 0<κ ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ s : ℂ, s.re= -ν → |s.im| ≤ κ*ν → ∀ σ t u : ℝ,
        IntervalIntegrable (fun v =>
          (lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ u)/
            lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ v))^2) volume t (max t u) := by
  obtain ⟨κ,hκ,he⟩ := low_frequency_amplitude_angular_actual_reference_nonzero ell A
  refine ⟨κ,hκ,he.mono ?_⟩
  intro ν hν s hs him σ t u
  have hn (v : ℝ) : lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ v) ≠ 0 :=
    hν s hs him _ (Or.inl (by simpa [exteriorRightHalfPlane,exterior_ray_re] using hA))
      (by simp [exterior_ray_re])
  exact ((continuous_const.div (low_frequency_amplitude_angular_reference_vertical_continuous ell s A σ hA)
    hn).pow 2).intervalIntegrable _ _

theorem low_frequency_amplitude_angular_actual_kernel_bound (ell : ℕ) (A : ℝ) (hA : 0<A) :
    ∃ κ B : ℝ, 0<κ ∧ 0<B ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ s : ℂ, s.re= -ν → |s.im| ≤ κ*ν → ∀ σ : ℝ, (σ=1 ∨ σ= -1) →
        0 ≤ (damping s σ).re → ∀ t u : ℝ, 0≤t →
          ‖lowFrequencyAmplitudeAngularKernel ell s A σ t u‖ ≤ B*max (u-t) 0 ∧
          ‖lowFrequencyAmplitudeAngularPathKernel ell s A σ t u‖ ≤ B*max (u-t) 0 := by
  obtain ⟨κ,B,hκ,hB,he⟩ := low_frequency_amplitude_angular_actual_reference_ratio ell A hA
  refine ⟨κ,B^2,hκ,pow_pos hB _,he.mono ?_⟩
  intro ν hν s hs him σ hσ hd t u ht
  have hb : ‖lowFrequencyAmplitudeAngularKernel ell s A σ t u‖ ≤ B^2*max (u-t) 0 := by
    by_cases htu : t≤u
    · rw [lowFrequencyAmplitudeAngularKernel,max_eq_right htu,max_eq_left (sub_nonneg.mpr htu)]
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const
        (a:=t) (b:=u) (C:=B^2)
        (f:=fun v => (lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ u)/
          lowFrequencyAmplitudeSheetReference ell s (exteriorRayPoint A 0 σ v))^2) (by
          intro v hv
          rw [uIoc_of_le htu] at hv
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (hν s hs him σ hσ hd v u (ht.trans hv.1.le) hv.2) 2)
      simpa only [abs_of_nonneg (sub_nonneg.mpr htu)] using hn
    · rw [lowFrequencyAmplitudeAngularKernel,max_eq_left (le_of_not_ge htu),integral_same]
      simp only [norm_zero]
      positivity
  refine ⟨hb,?_⟩
  rw [low_frequency_amplitude_angular_path_kernel ell s A t u hσ,norm_neg]
  exact hb

end RWZ
