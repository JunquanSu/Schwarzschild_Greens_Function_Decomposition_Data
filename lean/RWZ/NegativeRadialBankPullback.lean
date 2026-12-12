import RWZ.NegativeRadialBankPhase
import RWZ.LowFrequencyAmplitudeSheet
import RWZ.ExteriorJostODE
import RWZ.ExteriorJostSpaceODE

namespace RWZ.NegativeRadialBank
open Set Filter Complex ExteriorJost
open scoped Topology

noncomputable def pullbackValue (L : ℝ) (N : ℕ) (σ : ℝ) (X : ℂ) : ℂ :=
  bankFactor N σ*NegativeRadialContinuation.value L N (exteriorAnalyticRho X)

noncomputable def pullbackFirst (L : ℝ) (N : ℕ) (σ : ℝ) (X : ℂ) : ℂ :=
  bankFactor N σ*NegativeRadialContinuation.first L N (exteriorAnalyticRho X)

theorem pullback_value_hasDeriv {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) (σ : ℝ)
    {X : ℂ} (hX : X∈exteriorAnalyticDomain) (hr : (exteriorAnalyticRho X).re<0) :
    HasDerivAt (pullbackValue L N σ) (pullbackFirst L N σ X) X := by
  have h0 := NegativeRadialContinuation.radial_nonzero hr
  have h1 := NegativeRadialContinuation.shifted_nonzero hr
  have hd := ((NegativeRadialContinuation.value_hasDeriv hL hN hr).comp X
    (low_frequency_amplitude_sheet_rho_derivative X hX)).const_mul (bankFactor N σ)
  apply hd.congr_deriv
  unfold pullbackFirst lowFrequencyAmplitudeF
  field_simp (disch := simp [h0,h1]) [h0,h1]

theorem pullback_first_hasDeriv {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) (σ : ℝ)
    {X : ℂ} (hX : X∈exteriorAnalyticDomain) (hr : (exteriorAnalyticRho X).re<0) :
    HasDerivAt (pullbackFirst L N σ)
      ((((N:ℂ)/2)^2+complexRWPotential L (exteriorAnalyticRho X))*pullbackValue L N σ X) X := by
  have h0 := NegativeRadialContinuation.radial_nonzero hr
  have h1 := NegativeRadialContinuation.shifted_nonzero hr
  have hd := ((NegativeRadialContinuation.first_hasDeriv hL hN hr).comp X
    (low_frequency_amplitude_sheet_rho_derivative X hX)).const_mul (bankFactor N σ)
  apply hd.congr_deriv
  unfold pullbackValue lowFrequencyAmplitudeF
  field_simp (disch := simp [h0,h1]) [h0,h1]
  ring

theorem ray_hasDeriv (A σ t : ℝ) :
    HasDerivAt (fun u : ℝ=>exteriorRayPoint A 0 σ u) (speed σ) t := by
  have h := (((hasDerivAt_id (t:ℂ)).const_mul (speed σ)).const_add (A:ℂ)).comp_ofReal
  simpa only [ray_affine_identity,mul_one] using h

theorem actual_ray_value_hasDeriv {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N)
    {A σ t : ℝ} (hA : 0<A) (hr : (rayRho A σ t).re<0) :
    HasDerivAt (fun u : ℝ=>pullbackValue L N σ (exteriorRayPoint A 0 σ u))
      (speed σ*pullbackFirst L N σ (exteriorRayPoint A 0 σ t)) t := by
  exact (pullback_value_hasDeriv hL hN σ (ray_domain hA σ t) hr).scomp t (ray_hasDeriv A σ t)

theorem actual_ray_first_hasDeriv {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N)
    {A σ t : ℝ} (hA : 0<A) (hr : (rayRho A σ t).re<0) :
    HasDerivAt (fun u : ℝ=>pullbackFirst L N σ (exteriorRayPoint A 0 σ u))
      (speed σ*(((N:ℂ)/2)^2+complexRWPotential L (rayRho A σ t))*
        pullbackValue L N σ (exteriorRayPoint A 0 σ t)) t := by
  have h := (pullback_first_hasDeriv hL hN σ (ray_domain hA σ t) hr).scomp t (ray_hasDeriv A σ t)
  apply h.congr_deriv
  change speed σ*((((N:ℂ)/2)^2+complexRWPotential L (rayRho A σ t))*
    pullbackValue L N σ (exteriorRayPoint A 0 σ t))=_
  ring

end RWZ.NegativeRadialBank
