import RWZ.NonLatticeCutPoleBankPhase
import RWZ.NegativeRadialBank

namespace RWZ.NonLatticeCutPole.Bank
open Set Filter Complex ExteriorJost
open NegativeRadialBank
open scoped Topology

noncomputable def pullbackValue (L : ℝ) (β : ℝ) (σ : ℝ) (X : ℂ) : ℂ :=
  bankFactor β σ*Left.value L β (exteriorAnalyticRho X)

noncomputable def pullbackFirst (L : ℝ) (β : ℝ) (σ : ℝ) (X : ℂ) : ℂ :=
  bankFactor β σ*Left.first L β (exteriorAnalyticRho X)

theorem pullback_value_hasDeriv {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β) (σ : ℝ)
    {X : ℂ} (hX : X∈exteriorAnalyticDomain) (hr : (exteriorAnalyticRho X).re<0) :
    HasDerivAt (pullbackValue L β σ) (pullbackFirst L β σ X) X := by
  have h0 := NegativeRadialContinuation.radial_nonzero hr
  have h1 := NegativeRadialContinuation.shifted_nonzero hr
  have hd := ((Left.value_hasDeriv hL hβ hr).comp X
    (low_frequency_amplitude_sheet_rho_derivative X hX)).const_mul (bankFactor β σ)
  apply hd.congr_deriv
  unfold pullbackFirst lowFrequencyAmplitudeF
  field_simp (disch := simp [h0,h1]) [h0,h1]

theorem pullback_first_hasDeriv {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β) (σ : ℝ)
    {X : ℂ} (hX : X∈exteriorAnalyticDomain) (hr : (exteriorAnalyticRho X).re<0) :
    HasDerivAt (pullbackFirst L β σ)
      ((((β:ℂ)/2)^2+complexRWPotential L (exteriorAnalyticRho X))*pullbackValue L β σ X) X := by
  have h0 := NegativeRadialContinuation.radial_nonzero hr
  have h1 := NegativeRadialContinuation.shifted_nonzero hr
  have hd := ((Left.first_hasDeriv hL hβ hr).comp X
    (low_frequency_amplitude_sheet_rho_derivative X hX)).const_mul (bankFactor β σ)
  apply hd.congr_deriv
  unfold pullbackValue lowFrequencyAmplitudeF
  field_simp (disch := simp [h0,h1]) [h0,h1]
  ring

theorem actual_ray_value_hasDeriv {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β)
    {A σ t : ℝ} (hA : 0<A) (hr : (rayRho A σ t).re<0) :
    HasDerivAt (fun u : ℝ=>pullbackValue L β σ (exteriorRayPoint A 0 σ u))
      (speed σ*pullbackFirst L β σ (exteriorRayPoint A 0 σ t)) t := by
  exact (pullback_value_hasDeriv hL hβ σ (ray_domain hA σ t) hr).scomp t (ray_hasDeriv A σ t)

theorem actual_ray_first_hasDeriv {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β)
    {A σ t : ℝ} (hA : 0<A) (hr : (rayRho A σ t).re<0) :
    HasDerivAt (fun u : ℝ=>pullbackFirst L β σ (exteriorRayPoint A 0 σ u))
      (speed σ*(((β:ℂ)/2)^2+complexRWPotential L (rayRho A σ t))*
        pullbackValue L β σ (exteriorRayPoint A 0 σ t)) t := by
  have h := (pullback_first_hasDeriv hL hβ σ (ray_domain hA σ t) hr).scomp t (ray_hasDeriv A σ t)
  apply h.congr_deriv
  change speed σ*((((β:ℂ)/2)^2+complexRWPotential L (rayRho A σ t))*
    pullbackValue L β σ (exteriorRayPoint A 0 σ t))=_
  ring

end RWZ.NonLatticeCutPole.Bank
