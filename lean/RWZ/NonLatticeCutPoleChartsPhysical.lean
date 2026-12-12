import RWZ.NonLatticeCutPoleChartsEquation

namespace RWZ.NonLatticeCutPole.Charts
open Set Filter Metric Complex ExteriorJost
open NegativeRadialCharts
open scoped Topology

noncomputable def pullbackValue (L : ℝ) (β : ℝ) (upper : Bool) (X : ℂ) : ℂ :=
  Bank.bankFactor β (sign upper)*value L β upper (exteriorAnalyticRho X)
noncomputable def pullbackFirst (L : ℝ) (β : ℝ) (upper : Bool) (X : ℂ) : ℂ :=
  Bank.bankFactor β (sign upper)*first L β upper (exteriorAnalyticRho X)

theorem pullback_value_hasDeriv {L : ℝ} {β : ℝ} (hL : 0≤L) (hN : 0<β)
    {upper : Bool} {X : ℂ} (hX : X∈quadrant upper) :
    HasDerivAt (pullbackValue L β upper) (pullbackFirst L β upper X) X := by
  have hr := actual_rho_domain hX
  have h0 := radial_nonzero hr
  have h1 := shifted_nonzero hr
  have hd := ((value_hasDeriv hL hN hr).comp X
    (low_frequency_amplitude_sheet_rho_derivative X (Or.inl hX.1))).const_mul
      (Bank.bankFactor β (sign upper))
  apply hd.congr_deriv
  unfold pullbackFirst lowFrequencyAmplitudeF
  field_simp (disch := simp [h0,h1]) [h0,h1]

theorem pullback_first_hasDeriv {L : ℝ} {β : ℝ} (hL : 0≤L) (hN : 0<β)
    {upper : Bool} {X : ℂ} (hX : X∈quadrant upper) :
    HasDerivAt (pullbackFirst L β upper)
      ((((β:ℂ)/2)^2+complexRWPotential L (exteriorAnalyticRho X))*pullbackValue L β upper X) X := by
  have hr := actual_rho_domain hX
  have h0 := radial_nonzero hr
  have h1 := shifted_nonzero hr
  have hd := ((first_hasDeriv hL hN hr).comp X
    (low_frequency_amplitude_sheet_rho_derivative X (Or.inl hX.1))).const_mul
      (Bank.bankFactor β (sign upper))
  apply hd.congr_deriv
  unfold pullbackValue lowFrequencyAmplitudeF
  field_simp (disch := simp [h0,h1]) [h0,h1]
  ring

theorem pullback_value_analytic {L : ℝ} {β : ℝ} (hL : 0≤L) (hN : 0<β) (upper : Bool) :
    AnalyticOnNhd ℂ (pullbackValue L β upper) (quadrant upper) := by
  apply DifferentiableOn.analyticOnNhd _ (quadrant_open upper)
  exact fun _ hX=>(pullback_value_hasDeriv hL hN hX).differentiableAt.differentiableWithinAt

theorem pullback_first_analytic {L : ℝ} {β : ℝ} (hL : 0≤L) (hN : 0<β) (upper : Bool) :
    AnalyticOnNhd ℂ (pullbackFirst L β upper) (quadrant upper) := by
  apply DifferentiableOn.analyticOnNhd _ (quadrant_open upper)
  exact fun _ hX=>(pullback_first_hasDeriv hL hN hX).differentiableAt.differentiableWithinAt

end RWZ.NonLatticeCutPole.Charts
