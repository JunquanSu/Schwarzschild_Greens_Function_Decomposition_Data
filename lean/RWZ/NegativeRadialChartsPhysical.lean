import RWZ.NegativeRadialChartsEquation
import RWZ.NegativeRadialBank

namespace RWZ.NegativeRadialCharts
open Set Filter Metric Complex ExteriorJost
open scoped Topology

noncomputable def sign (upper : Bool) : ℝ := if upper then 1 else -1

theorem sign_cases (upper : Bool) : sign upper=1 ∨ sign upper= -1 := by
  cases upper <;> simp [sign]

def quadrant (upper : Bool) : Set ℂ := exteriorRightHalfPlane∩domain upper

theorem quadrant_open (upper : Bool) : IsOpen (quadrant upper) :=
  exterior_right_halfplane_open.inter (domain_open upper)

theorem quadrant_convex (upper : Bool) : Convex ℝ (quadrant upper) :=
  (convex_halfSpace_re_gt 0).inter (domain_convex upper)

theorem actual_rho_domain {upper : Bool} {X : ℂ} (hX : X∈quadrant upper) :
    exteriorAnalyticRho X∈domain upper := by
  have hi := exterior_analytic_inverse X (Or.inl hX.1)
  cases upper with
  | false =>
    have hx : X.im<0 := hX.2
    exact NegativeRadialBank.tortoise_negative_im (by rw [hi.2];exact hx)
  | true =>
    have hx : 0<X.im := hX.2
    exact exterior_tortoise_positive_im hi.1 (by rw [hi.2];exact hx)

noncomputable def pullbackValue (L : ℝ) (N : ℕ) (upper : Bool) (X : ℂ) : ℂ :=
  NegativeRadialBank.bankFactor N (sign upper)*value L N upper (exteriorAnalyticRho X)
noncomputable def pullbackFirst (L : ℝ) (N : ℕ) (upper : Bool) (X : ℂ) : ℂ :=
  NegativeRadialBank.bankFactor N (sign upper)*first L N upper (exteriorAnalyticRho X)

theorem pullback_value_hasDeriv {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N)
    {upper : Bool} {X : ℂ} (hX : X∈quadrant upper) :
    HasDerivAt (pullbackValue L N upper) (pullbackFirst L N upper X) X := by
  have hr := actual_rho_domain hX
  have h0 := radial_nonzero hr
  have h1 := shifted_nonzero hr
  have hd := ((value_hasDeriv hL hN hr).comp X
    (low_frequency_amplitude_sheet_rho_derivative X (Or.inl hX.1))).const_mul
      (NegativeRadialBank.bankFactor N (sign upper))
  apply hd.congr_deriv
  unfold pullbackFirst lowFrequencyAmplitudeF
  field_simp (disch := simp [h0,h1]) [h0,h1]

theorem pullback_first_hasDeriv {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N)
    {upper : Bool} {X : ℂ} (hX : X∈quadrant upper) :
    HasDerivAt (pullbackFirst L N upper)
      ((((N:ℂ)/2)^2+complexRWPotential L (exteriorAnalyticRho X))*pullbackValue L N upper X) X := by
  have hr := actual_rho_domain hX
  have h0 := radial_nonzero hr
  have h1 := shifted_nonzero hr
  have hd := ((first_hasDeriv hL hN hr).comp X
    (low_frequency_amplitude_sheet_rho_derivative X (Or.inl hX.1))).const_mul
      (NegativeRadialBank.bankFactor N (sign upper))
  apply hd.congr_deriv
  unfold pullbackValue lowFrequencyAmplitudeF
  field_simp (disch := simp [h0,h1]) [h0,h1]
  ring

theorem pullback_value_analytic {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) (upper : Bool) :
    AnalyticOnNhd ℂ (pullbackValue L N upper) (quadrant upper) := by
  apply DifferentiableOn.analyticOnNhd _ (quadrant_open upper)
  exact fun _ hX=>(pullback_value_hasDeriv hL hN hX).differentiableAt.differentiableWithinAt

theorem pullback_first_analytic {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) (upper : Bool) :
    AnalyticOnNhd ℂ (pullbackFirst L N upper) (quadrant upper) := by
  apply DifferentiableOn.analyticOnNhd _ (quadrant_open upper)
  exact fun _ hX=>(pullback_first_hasDeriv hL hN hX).differentiableAt.differentiableWithinAt

end RWZ.NegativeRadialCharts
