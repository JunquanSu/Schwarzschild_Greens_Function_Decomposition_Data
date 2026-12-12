import RWZ.LowFrequencyAmplitudeBankZeroResponseOrdered

namespace RWZ
open Set Filter ExteriorJost MeasureTheory intervalIntegral
open scoped Topology Interval

/-- Genuine finite convolution identity for the actual response column.
All fields and kernels are actual; the inverse-kernel identity is derived
from the ordinary zero RW ODE, never supplied as a hypothesis. -/
theorem low_frequency_amplitude_zero_response_finite_convolution (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) {t B : ℝ} (htB : t≤B) :
    IntervalIntegrable (fun u => lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*
      lowFrequencyAmplitudeVerticalR ell 0 A σ u*lowFrequencyAmplitudeZeroResponseKernel ell A σ u B) volume t B ∧
    lowFrequencyAmplitudeZeroResponseKernel ell A σ t B=
      lowFrequencyAmplitudeVerticalKernel ell 0 A σ t B*lowFrequencyAmplitudeVerticalR ell 0 A σ B-
        ∫ u in t..B,lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*
          lowFrequencyAmplitudeVerticalR ell 0 A σ u*lowFrequencyAmplitudeZeroResponseKernel ell A σ u B := by
  have hK := (low_frequency_amplitude_vertical_zero_kernel_regular ell (σ:=σ) hA).1 t
  have hR := low_frequency_amplitude_vertical_zero_R_continuous ell (σ:=σ) hA
  have hJ := (low_frequency_amplitude_zero_response_kernel_continuous ell hell hA hσ).2 B
  refine ⟨((hK.mul hR).mul hJ).intervalIntegrable t B,?_⟩
  let c := speed σ*lowFrequencyAmplitudeSheetPerturbation ell 0 (exteriorRayPoint A 0 σ B)*
    lowFrequencyAmplitudeZeroResponseM ell (exteriorRayPoint A 0 σ B)/
      lowFrequencyAmplitudeZeroResponseM ell (exteriorRayPoint A 0 σ t)
  have hN (u : ℝ) : lowFrequencyAmplitudeZeroResponseM ell (exteriorRayPoint A 0 σ u)≠0 :=
    low_frequency_amplitude_zero_response_M_ne_zero ell (by simpa [exterior_ray_re] using hA)
  have hJt : lowFrequencyAmplitudeZeroResponseKernel ell A σ t B=
      c*lowFrequencyAmplitudeZeroResponseGreen ell (exteriorRayPoint A 0 σ t) (exteriorRayPoint A 0 σ B) := by
    rw [lowFrequencyAmplitudeZeroResponseKernel,max_eq_right htB]
    dsimp [c]
    ring
  have hA0 : c*lowFrequencyAmplitudeZeroResponseReferenceGreen ell A σ t B=
      lowFrequencyAmplitudeVerticalKernel ell 0 A σ t B*lowFrequencyAmplitudeVerticalR ell 0 A σ B := by
    rw [low_frequency_amplitude_vertical_zero_kernel_primitive ell (σ:=σ) hA t B,max_eq_right htB,
      ←low_frequency_amplitude_zero_response_M_dictionary ell A σ B]
    dsimp [c,lowFrequencyAmplitudeZeroResponseReferenceGreen,lowFrequencyAmplitudeVerticalR]
    simp only [Complex.ofReal_zero,neg_zero]
    field_simp [hN t]
    ring
  have hint : c*(∫ u in t..B,speed σ*lowFrequencyAmplitudeZeroResponseReferenceGreen ell A σ t u*
      lowFrequencyAmplitudeSheetPerturbation ell 0 (exteriorRayPoint A 0 σ u)*
        lowFrequencyAmplitudeZeroResponseGreen ell (exteriorRayPoint A 0 σ u) (exteriorRayPoint A 0 σ B))=
      ∫ u in t..B,lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*
        lowFrequencyAmplitudeVerticalR ell 0 A σ u*lowFrequencyAmplitudeZeroResponseKernel ell A σ u B := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le htB] at hu
    dsimp only
    rw [low_frequency_amplitude_vertical_zero_kernel_primitive ell (σ:=σ) hA t u,max_eq_right hu.1,
      ←low_frequency_amplitude_zero_response_M_dictionary ell A σ u,
      lowFrequencyAmplitudeZeroResponseKernel,max_eq_right hu.2]
    dsimp [c,lowFrequencyAmplitudeZeroResponseReferenceGreen,lowFrequencyAmplitudeVerticalR]
    simp only [Complex.ofReal_zero,neg_zero]
    field_simp [hN t,hN u]
    ring
  rw [hJt,low_frequency_amplitude_zero_response_finite_resolvent ell hell (σ:=σ) hA htB,
    mul_sub,hA0,hint]

end RWZ
