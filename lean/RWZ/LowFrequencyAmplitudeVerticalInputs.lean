import RWZ.LowFrequencyAmplitudeLateralFrame
import RWZ.SphericalSheetSeparation
import RWZ.SphericalSheetComparison

namespace RWZ
open Set Filter ExteriorJost MeasureTheory intervalIntegral
open scoped Topology Interval

theorem low_frequency_amplitude_vertical_residual_dictionary (ell : ℕ) (ν : ℝ) (Z : ℂ) :
    lowFrequencyAmplitudeSheetPerturbation ell (-(ν:ℂ)) Z=sphericalSheetPerturbation ell ν Z := rfl

theorem low_frequency_amplitude_vertical_reference_dictionary (ell : ℕ) (ν : ℝ) (Z : ℂ) :
    lowFrequencyAmplitudeSheetReference ell (-(ν:ℂ)) Z=SphericalSheetComparison.reference ell ν Z := by
  simp only [lowFrequencyAmplitudeSheetReference,SphericalSheetComparison.reference,
    lowFrequencyAmplitudeEnvelope,neg_neg]

theorem low_frequency_amplitude_vertical_line_dictionary (A σ t : ℝ) :
    exteriorRayPoint A 0 σ t=SphericalSheetComparison.line A σ t := by
  apply Complex.ext <;> simp [exteriorRayPoint,SphericalSheetComparison.line]

noncomputable def lowFrequencyAmplitudeVerticalKernel (ell : ℕ) (ν A σ t u : ℝ) : ℂ :=
  ∫ v in t..max t u,
    (lowFrequencyAmplitudeSheetReference ell (-(ν:ℂ)) (exteriorRayPoint A 0 σ u)/
      lowFrequencyAmplitudeSheetReference ell (-(ν:ℂ)) (exteriorRayPoint A 0 σ v))^2

theorem low_frequency_amplitude_vertical_kernel_dictionary (ell : ℕ) (ν A σ t u : ℝ) :
    lowFrequencyAmplitudeVerticalKernel ell ν A σ t u=SphericalSheetComparison.kernel ell ν A σ t u := by
  simp only [lowFrequencyAmplitudeVerticalKernel,SphericalSheetComparison.kernel,
    low_frequency_amplitude_vertical_reference_dictionary,low_frequency_amplitude_vertical_line_dictionary]

/-- Exact bridge from byte-verified immutable reference helper to the
SAME physical comparison coefficient already used by the actual Jost. -/
theorem low_frequency_amplitude_vertical_actual_first_moment (ell : ℕ) (A : ℝ) (hA : 0<A) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ σ : ℝ, (σ=1 ∨ σ= -1) →
        IntegrableOn (fun t : ℝ => (1+t)*‖lowFrequencyAmplitudeSheetPerturbation ell (-(ν:ℂ))
          (exteriorRayPoint A 0 σ t)‖) (Ioi 0) ∧
        (∫ t : ℝ in Ioi 0,(1+t)*‖lowFrequencyAmplitudeSheetPerturbation ell (-(ν:ℂ))
          (exteriorRayPoint A 0 σ t)‖) ≤ K := by
  simpa only [low_frequency_amplitude_vertical_residual_dictionary,exteriorRayPoint,
    Complex.ofReal_zero,zero_mul,zero_add,add_zero] using spherical_sheet_actual_residual_first_moment ell A hA

theorem low_frequency_amplitude_vertical_actual_kernel_bound (ell : ℕ) (A : ℝ) (hA : 0<A) :
    ∃ B : ℝ, 0<B ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ σ : ℝ, (σ=1 ∨ σ= -1) → ∀ t u : ℝ, 0≤t →
        ‖lowFrequencyAmplitudeVerticalKernel ell ν A σ t u‖ ≤ B*max (u-t) 0 := by
  obtain ⟨B,hB,he⟩ := SphericalSheetComparison.actual_kernel_bound ell A hA
  refine ⟨B,hB,he.mono ?_⟩
  intro ν hν σ hσ t u ht
  rw [low_frequency_amplitude_vertical_kernel_dictionary]
  exact (hν σ hσ t u ht).1

end RWZ
