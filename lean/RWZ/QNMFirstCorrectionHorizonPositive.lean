import RWZ.QNMFirstCorrectionHorizonState
import RWZ.PhysicalIncidenceN1Transport

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric
open scoped Topology

/-- Same hatted horizon at the positive anchor, transported through the
actual finite real ODE. The compact source costs O(1/R^2), preserving the
proved first coefficient and both normalized rows. -/
theorem actual_positive_horizon_coordinates_first (ell : ℕ) (hell : 2≤ell) {a : ℝ} (ha : 0<a) :
    ∃R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀R : ℝ,R0≤R →∀s : ℂ,‖s+(R:ℂ)‖≤a →
      ‖PhysicalIncidenceN1.positiveCoordinates ell hell R s-correctedHCoordinates ell R s‖≤C/R := by
  obtain ⟨Rh,Ch,hRh,hCh,hH⟩ := actual_horizon_coordinates_first ell hell ha
  obtain ⟨Ct,hCt,hT⟩ := PhysicalIncidenceSmallTransport.physical_projector_error .axial ell hell
  let H := correctedHBound ell a
  let K := 2*Real.exp 2*(Ch+H)
  let C := Real.exp 2*Ct*K+Ch
  have hHn : 0≤H := corrected_H_bound_nonneg ell a
  have hK : 0≤K := by dsimp [K];positivity
  refine ⟨max Rh (max (PhysicalIncidenceProjector.threshold .axial ell a) 1),C,
    hRh.trans_le (le_max_left _ _),by dsimp [C];positivity,?_⟩
  intro R hR s hs
  have hRhR : Rh≤R := (le_max_left _ _).trans hR
  have hRj : PhysicalIncidenceProjector.threshold .axial ell a≤R :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hR1 : 1≤R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hp : 0<R := zero_lt_one.trans_le hR1
  have hRo := PhysicalIncidenceN1.real_cutoff ell ha hRj
  have him : |s.im|≤a := by
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using (Complex.abs_im_le_norm (s+(R:ℂ))).trans hs
  have herr := hH R hRhR s hs
  have hnorm : ‖horizonRegularizedLeadingCoordinates ell hell R s‖≤Ch+H := by
    have hh := norm_add_le (horizonRegularizedLeadingCoordinates ell hell R s-correctedHCoordinates ell R s)
      (correctedHCoordinates ell R s)
    rw [sub_add_cancel] at hh
    exact hh.trans ((add_le_add herr (corrected_horizon_target_bound ell hR1 him)).trans
      (add_le_add_right (div_le_self hCh.le hR1) _))
  have hseed : ‖PhysicalIncidenceProjector.hatAt .axial ell hell R s‖≤K := by
    have hid := congrArg (fun A : RadialState →L[ℂ] RadialState=>A (PhysicalIncidenceProjector.hatAt .axial ell hell R s))
      (horizon_period_leading_inverse_right s (-(1/(R:ℂ))))
    have hn := (ContinuousLinearMap.le_opNorm (horizonPeriodLeadingFrame s (-(1/(R:ℂ))))
      (horizonRegularizedLeadingCoordinates ell hell R s)).trans
      (mul_le_mul (horizon_period_leading_anchor_conditioning ha.le hRo hs).1 hnorm
        (norm_nonneg _) (by positivity))
    change ‖horizonPeriodLeadingFrame s (-(1/(R:ℂ)))
      (horizonPeriodLeadingInverse s (-(1/(R:ℂ))) (PhysicalIncidenceProjector.hatAt .axial ell hell R s))‖≤K at hn
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at hid
    rwa [hid] at hn
  have hdiff : ‖PhysicalIncidenceN1.positiveCoordinates ell hell R s-
      horizonRegularizedLeadingCoordinates ell hell R s‖≤(Real.exp 2*Ct*K)/R := by
    rw [←PhysicalIncidenceN1.free_coordinates ell hell hp s]
    change ‖horizonPeriodLeadingInverse s (1/(R:ℂ))
      (PhysicalIncidenceSmallTransport.normalizedHat .axial ell hell R (1/R) s)-
      horizonPeriodLeadingInverse s (1/(R:ℂ))
        (PhysicalIncidenceSmallTransport.exponential s (2/R) (PhysicalIncidenceProjector.hatAt .axial ell hell R s))‖≤_
    rw [←map_sub]
    have hb := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (PhysicalIncidenceN1.positive_frame_bounds ha.le hRo hs).2 (hT a R s ha hRj hs)
        (norm_nonneg _) (Real.exp_pos _).le)
    calc
      _ ≤ Real.exp 2*((Ct/R^2)*K) := hb.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hseed (by positivity)) (Real.exp_pos _).le)
      _ = (Real.exp 2*Ct*K)*(1/R^2) := by ring
      _ ≤ (Real.exp 2*Ct*K)*(1/R) := mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le hp (by nlinarith only [hR1] : R≤R^2)) (by positivity)
      _ = _ := by ring
  exact (norm_sub_le_norm_sub_add_norm_sub (PhysicalIncidenceN1.positiveCoordinates ell hell R s)
    (horizonRegularizedLeadingCoordinates ell hell R s) (correctedHCoordinates ell R s)).trans
      ((add_le_add hdiff herr).trans_eq (by dsimp [C];ring))

end RWZ.QNMFirstCorrection
