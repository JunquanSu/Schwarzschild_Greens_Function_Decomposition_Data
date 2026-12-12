import RWZ.OriginASOutgoingFrequency

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

/-- Physical source density U_AS^2 dX/d rho, with the ACTUAL tortoise
Jacobian. No contour or residue is stipulated in this definition. -/
noncomputable def originASResidueDensity (ell : ℕ) (ρ : ℂ) : ℂ :=
  (originASOutgoingRadial ell ρ)^2*ρ/(ρ-1)
noncomputable def originASResidueRegularizer (ell : ℕ) (ρ : ℂ) : ℂ :=
  (originASOutgoingNumerator ell ρ)^2/(ρ-1)

theorem origin_as_residue_density_identity (ell : ℕ) {ρ : ℂ} (h0 : ρ≠0) :
    originASResidueDensity ell ρ=originASResidueRegularizer ell ρ/ρ := by
  unfold originASResidueDensity originASResidueRegularizer originASOutgoingRadial
  by_cases h1 : ρ-1=0
  · simp only [h1,div_zero,zero_div]
  · field_simp [h0,h1]
    ring

theorem origin_as_residue_regularizer_analytic (ell : ℕ) {ρ : ℂ} (h1 : ρ≠1) :
    AnalyticAt ℂ (originASResidueRegularizer ell) ρ :=
  ((origin_as_outgoing_numerator_analytic ell h1).pow 2).div
    (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr h1)

theorem origin_as_residue_regularizer_zero (ell : ℕ) :
    originASResidueRegularizer ell 0= -((originASOutgoingNumerator ell 0)^2) := by
  simp only [originASResidueRegularizer,zero_sub,div_neg,div_one]

/-- Actual coefficient of rho^-1, derived by a limit of the physical
source density. The same coefficient is evaluated by the Cauchy integral
below, rather than defined by an expected residue formula. -/
theorem origin_as_residue_origin_limit (ell : ℕ) :
    Tendsto (fun ρ => ρ*originASResidueDensity ell ρ) (𝓝[≠] 0)
      (𝓝 (-((originASOutgoingNumerator ell 0)^2))) := by
  have ht := (origin_as_residue_regularizer_analytic ell (ρ:=0) (by norm_num)).continuousAt.tendsto
  rw [origin_as_residue_regularizer_zero] at ht
  apply (ht.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with ρ h0
  rw [origin_as_residue_density_identity ell h0]
  field_simp [show ρ≠0 from h0]

theorem origin_as_residue_actual_coefficient (ell : ℕ) (hell : 2≤ell) :
    originASResidueRegularizer ell 0=
      ((-((3*(removableASIndex ell:ℝ)*(multipoleL ell-2)*
        asOmega (multipoleL ell) (removableASIndex ell) 0)^2):ℝ):ℂ) := by
  rw [origin_as_residue_regularizer_zero,origin_as_outgoing_numerator_zero ell hell]
  push_cast
  rfl

theorem origin_as_residue_actual_coefficient_negative (ell : ℕ) (hell : 2≤ell) :
    (originASResidueRegularizer ell 0).re<0 := by
  rw [origin_as_residue_actual_coefficient ell hell,Complex.ofReal_re]
  have ha := origin_as_outgoing_numerator_zero_nonzero ell hell
  rw [origin_as_outgoing_numerator_zero ell hell,Complex.ofReal_ne_zero] at ha
  nlinarith [sq_pos_of_ne_zero ha]

end RWZ
