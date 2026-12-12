import RWZ.PIAEndpointClassificationModel

namespace RWZ.RightJost
open Real Complex Set Filter MeasureTheory
open scoped Topology

theorem pia_endpoint_leading_norm (p : Parity) (ν : ℝ) :
    ‖piaEndpointLeading p ν‖=2*|Real.cos (2*Real.pi*ν)/ν| := by
  have he : piaEndpointLeading p ν=
      (2*Complex.I*(piaEndpointParityPhase p:ℂ))*
        ((Real.cos (2*Real.pi*ν)/ν:ℝ):ℂ) := by
    unfold piaEndpointLeading
    push_cast
    ring
  rw [he,norm_mul,norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs,pia_endpoint_parity_phase_abs,Complex.norm_real,Real.norm_eq_abs]
  norm_num

theorem pia_endpoint_leading_not_integrable (p : Parity) {a : ℝ} (ha : 0<a) :
    ¬ IntegrableOn (piaEndpointLeading p) (Ioi a) := by
  intro hi
  apply cosine_over_x_not_integrable ha (by positivity : 2*Real.pi≠0)
  apply (hi.norm.const_mul (1/2:ℝ)).mono' (by
    apply Measurable.aestronglyMeasurable
    fun_prop)
  filter_upwards [] with ν
  rw [pia_endpoint_leading_norm,Real.norm_eq_abs]
  linarith

/-- CONDITIONAL actual-front nonabsolute classification. Its only physical
asymptotic premise is displayed. No origin or outside-time claim follows. -/
theorem pia_endpoint_not_absolute_given_strength (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {X Y ν0 Cq : ℝ} (hX : 0<X) (hY : 0<Y) (hCq : 0≤Cq)
    (hq : ∀ ν : ℝ, ν0≤ν →
      |niaStrengthReal p ell ν-4*piaEndpointParityPhase p*Real.cos (2*Real.pi*ν)|≤Cq/Real.sqrt ν) :
    ¬ IntegrableOn (fun ν => piaCutDensity p ell ν X Y (X+Y)) (Ioi (max 1 ν0)) := by
  have hrem := pia_endpoint_remainder_integrable_given_strength p ell hell hX hY hCq hq
  apply nonintegrable_of_integrable_sub
    (pia_endpoint_leading_not_integrable p
      (lt_of_lt_of_le zero_lt_one (le_max_left 1 ν0)))
  exact hrem

end RWZ.RightJost
