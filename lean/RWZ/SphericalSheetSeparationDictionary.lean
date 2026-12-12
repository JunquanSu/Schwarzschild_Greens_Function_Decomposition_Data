import RWZ.SphericalSheetSeparationIntegral

namespace RWZ
open Polynomial Complex

theorem spherical_sheet_radial_physical_dictionary (ell : ℕ) {r : ℂ} (hr : r ≠ 0) :
    lowFrequencyAmplitudeRadialRW ((ell:ℂ)*((ell:ℂ)+1)) r = exteriorRadialQ .axial ell r := by
  simp only [lowFrequencyAmplitudeRadialRW,lowFrequencyAmplitudeF,
    exteriorRadialQ,complexRWPotential,multipoleL]
  push_cast
  field_simp [hr]
  ring

theorem spherical_sheet_radial_residual_identity (ell : ℕ) (s : ℂ) {r : ℂ}
    (hr : r ≠ 0) (hp : (lowFrequencyAmplitudeComplexPolynomial ell).eval (s*r) ≠ 0) :
    (lowFrequencyAmplitudeF r)^2*lowFrequencyAmplitudeEnvelopeSecond ell s r+
      (lowFrequencyAmplitudeF r/r^2-2*s*lowFrequencyAmplitudeF r)*
        lowFrequencyAmplitudeEnvelopeFirst ell s r-
      exteriorRadialQ .axial ell r*lowFrequencyAmplitudeEnvelope ell s r =
    (lowFrequencyAmplitudeF r/r^3*sphericalSheetResidualQuotient ell (s*r))*
      lowFrequencyAmplitudeEnvelope ell s r := by
  have he : sphericalSheetResidualQuotient ell (s*r)*lowFrequencyAmplitudeEnvelope ell s r =
      lowFrequencyAmplitudeResidualEnvelope ell s r := by
    dsimp [sphericalSheetResidualQuotient,lowFrequencyAmplitudeEnvelope,
      lowFrequencyAmplitudeResidualEnvelope]
    field_simp [hr,hp]
  rw [←spherical_sheet_radial_physical_dictionary ell hr,
    low_frequency_amplitude_rw_reference_residual ell s r hr,
    ←low_frequency_amplitude_residual_envelope_identity ell s r hr,←he]
  ring

/-- The bounded coefficient is exactly the residual in the actual RW
tortoise envelope operator on the SAME inverse-log sheet. Reference
nonzero is the primitive guard discharged by the uniform actual lower
bound for every sufficiently small positive nu. No residual identity
or physical potential identification is a caller premise. -/
theorem spherical_sheet_actual_residual_identity (ell : ℕ) (ν : ℝ) (Z : ℂ)
    (hZ : Z ∈ exteriorAnalyticDomain)
    (hp : (lowFrequencyAmplitudeComplexPolynomial ell).eval
      (-(ν:ℂ)*exteriorAnalyticRho Z) ≠ 0) :
    let r := exteriorAnalyticRho Z
    (lowFrequencyAmplitudeF r)^2*lowFrequencyAmplitudeEnvelopeSecond ell (-(ν:ℂ)) r+
      (lowFrequencyAmplitudeF r/r^2-2*(-(ν:ℂ))*lowFrequencyAmplitudeF r)*
        lowFrequencyAmplitudeEnvelopeFirst ell (-(ν:ℂ)) r-
      exteriorPotential .axial ell Z*lowFrequencyAmplitudeEnvelope ell (-(ν:ℂ)) r =
    sphericalSheetPerturbation ell ν Z*lowFrequencyAmplitudeEnvelope ell (-(ν:ℂ)) r := by
  exact spherical_sheet_radial_residual_identity ell (-(ν:ℂ))
    (exterior_slit_rho_ne_zero (exterior_analytic_inverse Z hZ).1) hp

end RWZ
