import RWZ.QNMFirstCorrectionReturnEndpoint

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric ExteriorCriticalReturn
open scoped Topology

noncomputable def correctedUCoordinates (ell : ℕ) (R : ℝ) (s : ℂ) : RadialState :=
  ((2*I+2*(alpha ell:ℂ)/(sqrt R:ℂ))/(horizonPeriodLeadingMu s),1)

/-- Actual canonical UP coefficients in the common GLOBAL physical wave
basis at +1/R. Original-family identity, both rows, and the critical phase
are proved before this error is asserted. -/
theorem actual_up_coordinates_first (ell : ℕ) (hell : 2≤ell) {a : ℝ} (ha : 0<a) :
    ∃R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀R : ℝ,R0≤R →∀s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖PhysicalIncidenceN1.upCoordinates ell a R s-correctedUCoordinates ell R s‖≤C/R := by
  obtain ⟨R0,C,hR0,hC,hb⟩ := actual_UP_return_coefficients_first ell hell ha
  let F := horizonRegularizedLeadingPhaseBound a
  refine ⟨R0,max C (F*C),hR0,hC.trans_le (le_max_left _ _),?_⟩
  intro R hR s hs
  have hRp : 0<R := hR0.trans_le hR
  have he := hb R hR s hs
  have h1 := (norm_fst_le _).trans he
  have h2 := (norm_snd_le _).trans he
  let μ := horizonPeriodLeadingMu s
  have hμ : μ≠0 := horizon_period_leading_mu_ne_zero s
  have him : |s.im|≤a := by
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using (Complex.abs_im_le_norm (s+(R:ℂ))).trans hs
  have hF : ‖μ⁻¹‖≤F := horizon_regularized_leading_phase_bound him
  have hid : incomingPlane ell a R PhysicalIncidenceDisk.height s-
      (2*I+2*(alpha ell:ℂ)/(sqrt R:ℂ))/μ=
      μ⁻¹*(μ*incomingPlane ell a R PhysicalIncidenceDisk.height s-(2*I+2*(alpha ell:ℂ)/(sqrt R:ℂ))) := by
    field_simp [hμ]
    ring
  change max ‖incomingPlane ell a R PhysicalIncidenceDisk.height s-
    (2*I+2*(alpha ell:ℂ)/(sqrt R:ℂ))/μ‖ ‖outgoingPlane ell a R PhysicalIncidenceDisk.height s-1‖≤_
  apply max_le
  · rw [hid,norm_mul]
    exact (mul_le_mul hF h2 (norm_nonneg _) (Real.exp_pos _).le).trans
      ((by ring : F*(C/R)=(F*C)/R).le.trans
        (div_le_div_of_nonneg_right (le_max_right _ _) hRp.le))
  · exact h1.trans (div_le_div_of_nonneg_right (le_max_left _ _) hRp.le)

end RWZ.QNMFirstCorrection
