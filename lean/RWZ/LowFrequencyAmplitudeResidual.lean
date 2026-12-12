import RWZ.LowFrequencyAmplitudeReference

namespace RWZ
open Polynomial Filter
open scoped Topology

noncomputable def lowFrequencyAmplitudeF (r : ℂ) : ℂ := 1-1/r

noncomputable def lowFrequencyAmplitudeRadialRW (L r : ℂ) : ℂ :=
  lowFrequencyAmplitudeF r*(L/r^2-3/r^3)

/-- Exact operator identity. The phase exp(-s X), not exp(-s rho), is used
in the conjugated physical radial operator on the left. -/
theorem low_frequency_amplitude_rw_residual_algebra (L s r y dy ddy : ℂ) (hr : r ≠ 0) :
    (lowFrequencyAmplitudeF r)^2*ddy+
      (lowFrequencyAmplitudeF r/r^2-2*s*lowFrequencyAmplitudeF r)*dy-
      lowFrequencyAmplitudeRadialRW L r*y =
    lowFrequencyAmplitudeF r/r^3*(-r^2*ddy+r*dy+3*y)+
      lowFrequencyAmplitudeF r*(ddy-2*s*dy-L/r^2*y) := by
  dsimp [lowFrequencyAmplitudeF,lowFrequencyAmplitudeRadialRW]
  simp only [div_eq_mul_inv,inv_pow,one_mul]
  linear_combination (1-r⁻¹)*r⁻¹*((r*r⁻¹+1)*ddy-r⁻¹*dy)*(mul_inv_cancel₀ hr)

theorem low_frequency_amplitude_rw_reference_residual (ell : ℕ) (s r : ℂ) (hr : r ≠ 0) :
    (lowFrequencyAmplitudeF r)^2*lowFrequencyAmplitudeEnvelopeSecond ell s r+
      (lowFrequencyAmplitudeF r/r^2-2*s*lowFrequencyAmplitudeF r)*
        lowFrequencyAmplitudeEnvelopeFirst ell s r-
      lowFrequencyAmplitudeRadialRW ((ell:ℂ)*((ell:ℂ)+1)) r*
        lowFrequencyAmplitudeEnvelope ell s r =
      lowFrequencyAmplitudeF r/r^3*
        (-r^2*lowFrequencyAmplitudeEnvelopeSecond ell s r+
          r*lowFrequencyAmplitudeEnvelopeFirst ell s r+3*lowFrequencyAmplitudeEnvelope ell s r) := by
  rw [low_frequency_amplitude_rw_residual_algebra _ _ _ _ _ _ hr,
    low_frequency_amplitude_envelope_flat_ode ell s hr,mul_zero,add_zero]

/-- This potential in the residual is the actual physical RW potential. -/
theorem low_frequency_amplitude_radial_rw_actual (ell : ℕ) (X : ℝ) :
    lowFrequencyAmplitudeRadialRW ((ell:ℂ)*((ell:ℂ)+1)) (exteriorRho X:ℂ) =
      (physicalRW (multipoleL ell) X:ℂ) := by
  have hr : (exteriorRho X:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one (exterior_rho_gt_one X)))
  simp only [physicalRW,rwPotential,exteriorZ,multipoleL,lowFrequencyAmplitudeRadialRW,
    lowFrequencyAmplitudeF]
  push_cast
  field_simp [hr]
  ring

theorem low_frequency_amplitude_reference_first_derivative (ell : ℕ) (s : ℂ) (X : ℝ) :
    HasDerivAt (lowFrequencyAmplitudeReferenceFirst ell s)
      ((s^2+(physicalRW (multipoleL ell) X:ℂ))*lowFrequencyAmplitudeReference ell s X+
        Complex.exp (-s*(X:ℂ))*lowFrequencyAmplitudeF (exteriorRho X:ℂ)/(exteriorRho X:ℂ)^3*
          (-(exteriorRho X:ℂ)^2*lowFrequencyAmplitudeEnvelopeSecond ell s (exteriorRho X:ℂ)+
            (exteriorRho X:ℂ)*lowFrequencyAmplitudeEnvelopeFirst ell s (exteriorRho X:ℂ)+
              3*lowFrequencyAmplitudeEnvelope ell s (exteriorRho X:ℂ))) X := by
  let r := (exteriorRho X:ℂ)
  have hr : r ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one (exterior_rho_gt_one X)))
  have hrho : HasDerivAt (fun Y : ℝ => (exteriorRho Y:ℂ)) (lowFrequencyAmplitudeF r) X := by
    convert (exterior_rho_derivative X).ofReal_comp using 1
    dsimp [lowFrequencyAmplitudeF,r]
    push_cast
    change 1-1/r = (r-1)/r
    rw [sub_div,div_self hr]
  have hF : HasDerivAt (fun Y : ℝ => lowFrequencyAmplitudeF (exteriorRho Y:ℂ))
      (lowFrequencyAmplitudeF r/r^2) X := by
    have h := ((hasDerivAt_inv hr).comp X hrho).const_sub (1:ℂ)
    convert h using 1 <;> simp [lowFrequencyAmplitudeF,Function.comp_def,div_eq_mul_inv,mul_comm]
  have hy := (low_frequency_amplitude_envelope_derivative ell s hr).comp X hrho
  have hj := (low_frequency_amplitude_envelope_second_derivative ell s hr).comp X hrho
  have h := (complex_horizon_exp_derivative (-s) X).mul
    ((hF.mul hj).sub (hy.const_mul s))
  have hres := low_frequency_amplitude_rw_reference_residual ell s r hr
  rw [low_frequency_amplitude_radial_rw_actual ell X] at hres
  convert h using 1
  · funext Y
    have hrY : (exteriorRho Y:ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans zero_lt_one (exterior_rho_gt_one Y)))
    dsimp [lowFrequencyAmplitudeReferenceFirst,lowFrequencyAmplitudeF]
    push_cast
    field_simp [hrY]
  · dsimp [lowFrequencyAmplitudeReference,Function.comp_apply]
    dsimp [r] at hres ⊢
    linear_combination -(Complex.exp (-s*(X:ℂ)))*hres

end RWZ
