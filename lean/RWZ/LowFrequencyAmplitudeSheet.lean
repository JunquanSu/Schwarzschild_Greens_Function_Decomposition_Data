import RWZ.LowFrequencyAmplitudeJet

namespace RWZ
open Set Filter Polynomial
open scoped Topology

theorem low_frequency_amplitude_sheet_rho_derivative (Z : ℂ) (hZ : Z ∈ exteriorAnalyticDomain) :
    HasDerivAt exteriorAnalyticRho (lowFrequencyAmplitudeF (exteriorAnalyticRho Z)) Z := by
  rcases hZ with hr|hf
  · have he : exteriorAnalyticRho =ᶠ[𝓝 Z] exteriorComplexRho := by
      filter_upwards [exterior_right_halfplane_open.mem_nhds hr] with Y hY
      exact exterior_analytic_rho_right Y hY
    rw [exterior_analytic_rho_right Z hr]
    have hn := exterior_slit_rho_ne_zero (exterior_complex_inverse Z hr).1
    convert (exterior_complex_derivative Z hr).congr_of_eventuallyEq he using 1
    dsimp [lowFrequencyAmplitudeF]
    field_simp
  · have he : exteriorAnalyticRho =ᶠ[𝓝 Z] exteriorFarRho := by
      filter_upwards [exterior_far_domain_open.mem_nhds hf] with Y hY
      exact exterior_analytic_rho_far Y hY
    rw [exterior_analytic_rho_far Z hf]
    have hn := exterior_slit_rho_ne_zero (exterior_far_inverse Z hf).2.2.1
    convert (exterior_far_derivative Z hf).congr_of_eventuallyEq he using 1
    dsimp [lowFrequencyAmplitudeF]
    field_simp

noncomputable def lowFrequencyAmplitudeSheetReference (ell : ℕ) (s Z : ℂ) : ℂ :=
  Complex.exp (-s*Z)*lowFrequencyAmplitudeEnvelope ell s (exteriorAnalyticRho Z)

noncomputable def lowFrequencyAmplitudeSheetFirst (ell : ℕ) (s Z : ℂ) : ℂ :=
  Complex.exp (-s*Z)*(lowFrequencyAmplitudeF (exteriorAnalyticRho Z)*
    lowFrequencyAmplitudeEnvelopeFirst ell s (exteriorAnalyticRho Z)-
      s*lowFrequencyAmplitudeEnvelope ell s (exteriorAnalyticRho Z))

theorem low_frequency_amplitude_sheet_reference_derivative (ell : ℕ) (s Z : ℂ)
    (hZ : Z ∈ exteriorAnalyticDomain) :
    HasDerivAt (lowFrequencyAmplitudeSheetReference ell s) (lowFrequencyAmplitudeSheetFirst ell s Z) Z := by
  have hr := low_frequency_amplitude_sheet_rho_derivative Z hZ
  have hn := exterior_slit_rho_ne_zero (exterior_analytic_inverse Z hZ).1
  have hy := (low_frequency_amplitude_envelope_derivative ell s hn).comp Z hr
  have he : HasDerivAt (fun Y : ℂ => Complex.exp (-s*Y)) (-s*Complex.exp (-s*Z)) Z := by
    simpa [mul_comm] using ((hasDerivAt_id Z).const_mul (-s)).cexp
  convert he.mul hy using 1
  dsimp [lowFrequencyAmplitudeSheetFirst]
  ring

theorem low_frequency_amplitude_sheet_radial_rw_actual (ell : ℕ) (Z : ℂ)
    (hZ : Z ∈ exteriorAnalyticDomain) :
    lowFrequencyAmplitudeRadialRW ((ell:ℂ)*((ell:ℂ)+1)) (exteriorAnalyticRho Z) =
      exteriorPotential .axial ell Z := by
  have hn := exterior_slit_rho_ne_zero (exterior_analytic_inverse Z hZ).1
  dsimp [lowFrequencyAmplitudeRadialRW,lowFrequencyAmplitudeF,exteriorPotential,
    exteriorRadialQ,complexRWPotential,multipoleL]
  push_cast
  field_simp [hn]
  ring

/-- Actual ordinary two-row reference state and actual RW residual on
the frozen Log sheet, including the far vertical sectors. No UP matching
or uniform lateral error estimate is supplied as a premise/conclusion. -/
theorem low_frequency_amplitude_sheet_first_derivative (ell : ℕ) (s Z : ℂ)
    (hZ : Z ∈ exteriorAnalyticDomain) :
    HasDerivAt (lowFrequencyAmplitudeSheetFirst ell s)
      ((s^2+exteriorPotential .axial ell Z)*lowFrequencyAmplitudeSheetReference ell s Z+
        Complex.exp (-s*Z)*lowFrequencyAmplitudeF (exteriorAnalyticRho Z)/(exteriorAnalyticRho Z)^3*
          lowFrequencyAmplitudeResidualEnvelope ell s (exteriorAnalyticRho Z)) Z := by
  let r := exteriorAnalyticRho Z
  have hn : r ≠ 0 := exterior_slit_rho_ne_zero (exterior_analytic_inverse Z hZ).1
  have hr := low_frequency_amplitude_sheet_rho_derivative Z hZ
  have hy := (low_frequency_amplitude_envelope_derivative ell s hn).comp Z hr
  have hj := (low_frequency_amplitude_envelope_second_derivative ell s hn).comp Z hr
  have hF : HasDerivAt (fun Y => lowFrequencyAmplitudeF (exteriorAnalyticRho Y))
      (lowFrequencyAmplitudeF r/r^2) Z := by
    convert ((hasDerivAt_inv hn).comp Z hr).const_sub (1:ℂ) using 1
    dsimp [lowFrequencyAmplitudeF]
    field_simp [hn]
    ring
  have he : HasDerivAt (fun Y : ℂ => Complex.exp (-s*Y)) (-s*Complex.exp (-s*Z)) Z := by
    simpa [mul_comm] using ((hasDerivAt_id Z).const_mul (-s)).cexp
  have h := he.mul ((hF.mul hj).sub (hy.const_mul s))
  have hres := low_frequency_amplitude_rw_reference_residual ell s r hn
  rw [low_frequency_amplitude_sheet_radial_rw_actual ell Z hZ] at hres
  convert h using 1
  dsimp [lowFrequencyAmplitudeSheetReference,Function.comp_apply]
  rw [low_frequency_amplitude_residual_envelope_identity ell s r hn]
  linear_combination -(Complex.exp (-s*Z))*hres

end RWZ
