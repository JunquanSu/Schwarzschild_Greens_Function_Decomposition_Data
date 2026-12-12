import RWZ.LowFrequencyAmplitudeBankZeroResponseFinite

namespace RWZ
open Set Filter ExteriorJost MeasureTheory intervalIntegral
open scoped Topology Interval

/-- True reduction-of-order propagation kernel of the actual corrected
zero reference. The factor speed is the ordinary spatial dZ, not v². -/
noncomputable def lowFrequencyAmplitudeZeroResponseReferenceGreen (ell : ℕ) (A σ t u : ℝ) : ℂ :=
  speed σ*lowFrequencyAmplitudeZeroResponseM ell (exteriorRayPoint A 0 σ t)*
    lowFrequencyAmplitudeZeroResponseM ell (exteriorRayPoint A 0 σ u)*
      (lowFrequencyAmplitudeVerticalPrimitive ell 0 A σ u-lowFrequencyAmplitudeVerticalPrimitive ell 0 A σ t)

/-- Actual finite zero-resolvent Green identity. Every kernel, residual
and state is fixed by the actual RW/reference ODE. No Green identity,
normalization, zero-free static-UP field or matching is supplied. -/
theorem low_frequency_amplitude_zero_response_finite_resolvent (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) {t B : ℝ} (htB : t≤B) :
    lowFrequencyAmplitudeZeroResponseGreen ell (exteriorRayPoint A 0 σ t) (exteriorRayPoint A 0 σ B)=
      lowFrequencyAmplitudeZeroResponseReferenceGreen ell A σ t B-
        ∫ u in t..B,speed σ*lowFrequencyAmplitudeZeroResponseReferenceGreen ell A σ t u*
          lowFrequencyAmplitudeSheetPerturbation ell 0 (exteriorRayPoint A 0 σ u)*
            lowFrequencyAmplitudeZeroResponseGreen ell (exteriorRayPoint A 0 σ u) (exteriorRayPoint A 0 σ B) := by
  let M := fun u => lowFrequencyAmplitudeZeroResponseM ell (exteriorRayPoint A 0 σ u)
  let P := lowFrequencyAmplitudeVerticalPrimitive ell 0 A σ
  let G := fun u => lowFrequencyAmplitudeZeroResponseGreen ell (exteriorRayPoint A 0 σ u) (exteriorRayPoint A 0 σ B)
  let f := fun u => lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*
    lowFrequencyAmplitudeVerticalR ell 0 A σ u*lowFrequencyAmplitudeZeroResponseColumn ell A σ B u
  have hM (u : ℝ) : M u=lowFrequencyAmplitudeVerticalM ell 0 A σ u :=
    low_frequency_amplitude_zero_response_M_dictionary ell A σ u
  have hn (u : ℝ) : M u≠0 := low_frequency_amplitude_zero_response_M_ne_zero ell (by
    simpa [exterior_ray_re] using hA)
  have hf := low_frequency_amplitude_zero_response_column_finite ell hell (σ:=σ) hA htB
  rw [(low_frequency_amplitude_zero_response_column_terminal ell hell (σ:=σ) hA B).1,
    (low_frequency_amplitude_zero_response_column_terminal ell hell (σ:=σ) hA B).2] at hf
  have he : speed σ*M B*(P B-P t)-G t/M t=∫ u in t..B,f u := by
    change 0-(-speed σ*M B)*(P B-P t)-G t/M t=∫ u in t..B,f u at hf
    linear_combination hf
  have hi : M t*(∫ u in t..B,f u)=
      ∫ u in t..B,speed σ*lowFrequencyAmplitudeZeroResponseReferenceGreen ell A σ t u*
        lowFrequencyAmplitudeSheetPerturbation ell 0 (exteriorRayPoint A 0 σ u)*G u := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le htB] at hu
    dsimp only [f]
    rw [low_frequency_amplitude_vertical_zero_kernel_primitive ell (σ:=σ) hA t u,max_eq_right hu.1,←hM u]
    change M t*((M u)^2*(P u-P t)*lowFrequencyAmplitudeVerticalR ell 0 A σ u*(G u/M u))=_
    dsimp [lowFrequencyAmplitudeZeroResponseReferenceGreen,lowFrequencyAmplitudeVerticalR,M,P]
    simp only [Complex.ofReal_zero,neg_zero]
    have hnu : lowFrequencyAmplitudeZeroResponseM ell (exteriorRayPoint A 0 σ u)≠0 := hn u
    field_simp [hnu]
    ring
  have hc : M t*(∫ u in t..B,f u)=lowFrequencyAmplitudeZeroResponseReferenceGreen ell A σ t B-G t := by
    rw [←he]
    change M t*(speed σ*M B*(P B-P t)-G t/M t)=speed σ*M t*M B*(P B-P t)-G t
    field_simp [hn t]
    ring
  rw [hi] at hc
  change G t=lowFrequencyAmplitudeZeroResponseReferenceGreen ell A σ t B-_
  linear_combination hc

end RWZ
