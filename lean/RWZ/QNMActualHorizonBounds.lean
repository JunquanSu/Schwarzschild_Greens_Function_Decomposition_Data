import RWZ.QNMActualHorizonForward
import RWZ.QNMActualRadialDecay

namespace RWZ.QNMActualHorizon
open Real Complex Set Filter MeasureTheory Metric
open scoped Topology

/-- Actual HRL error also gives bounded initial coefficients and actual
physical anchor state. No desired horizon/entry bound is a premise. -/
theorem actual_anchor_ready (ell : ℕ) (hell : 2≤ell) {a : ℝ} (ha : 0<a) :
    ∃ R0 C : ℝ,0<R0 ∧ 0<C ∧ ∀ R : ℝ,R0≤R →
      PhysicalIncidenceProjector.threshold .axial ell a≤R ∧ 8*(a+1)≤R ∧
      ∀ s : ℂ,‖s+(R:ℂ)‖≤a →
        ‖horizonRegularizedLeadingCoordinates ell hell R s-horizonRegularizedLeadingTarget s‖≤C/sqrt R ∧
        ‖horizonRegularizedLeadingCoordinates ell hell R s‖≤horizonRegularizedLeadingTargetBound a+C ∧
        ‖PhysicalIncidenceProjector.hatAt .axial ell hell R s‖≤
          2*Real.exp 2*(horizonRegularizedLeadingTargetBound a+C) := by
  obtain ⟨Rh,C,hRh,hC,hb⟩ := horizon_regularized_leading_actual_error ell hell ha
  refine ⟨max Rh (max (PhysicalIncidenceProjector.threshold .axial ell a) (8*(a+1))),C,
    lt_of_lt_of_le hRh (le_max_left _ _),hC,?_⟩
  intro R hR
  have hRj := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hRg : 8*(a+1)≤R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hR1 : 1≤R := by linarith
  have hRo : horizonCriticalOuterLegCutoff a≤R := by unfold horizonCriticalOuterLegCutoff; linarith
  refine ⟨hRj,hRg,?_⟩
  intro s hs
  have he := hb R ((le_max_left _ _).trans hR) s hs
  have htar := horizon_regularized_leading_target_bound
    ((horizon_critical_outer_leg_disk ha.le hRo hs).2.2.2)
  have hCs : C/sqrt R≤C := div_le_self hC.le (by simpa using sqrt_le_sqrt hR1)
  have hnorm := norm_sub_norm_le (horizonRegularizedLeadingCoordinates ell hell R s) (horizonRegularizedLeadingTarget s)
  have hc : ‖horizonRegularizedLeadingCoordinates ell hell R s‖≤horizonRegularizedLeadingTargetBound a+C := by
    linarith
  refine ⟨he,hc,?_⟩
  rw [actual_anchor_reconstruct ell hell R s]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
    (horizon_period_leading_anchor_conditioning ha.le hRo hs).1 hc (norm_nonneg _) (by positivity))

/-- Exact physical free frame with outgoing weight; both rows retain the
suppressed incoming mode exp(2sX). -/
theorem positive_weighted_frame (s : ℂ) (X : ℝ) (c : RadialState) :
    Complex.exp (s*(X:ℂ)) • (horizonPeriodLeadingFrame s (X:ℂ) c)=
      (c.1*Complex.exp (2*s*(X:ℂ))+c.2,c.1*Complex.exp (2*s*(X:ℂ))-c.2) := by
  have hsq : Complex.exp (s*(X:ℂ))*Complex.exp (s*(X:ℂ))=Complex.exp (2*s*(X:ℂ)) := by
    rw [←Complex.exp_add]; congr 1; ring
  rw [horizon_period_leading_frame_apply]
  simp only [Prod.smul_mk,smul_eq_mul,mul_add,mul_sub,←mul_assoc,hsq,
    horizon_period_leading_exp_cancel,one_mul]
  apply Prod.ext <;> dsimp only <;> ring

/-- Generic finite-frame suppression. The actual horizon consumer
supplies both coefficient premises from the proved HRL theorem. -/
theorem forward_frame_error {a R X C H : ℝ} {s : ℂ} {c d : RadialState}
    (hR : 1≤R) (hX : 0<X) (haR : 2*a≤R) (hs : ‖s+(R:ℂ)‖≤a)
    (hc : ‖c‖≤H) (he : ‖c-d‖≤C/sqrt R) :
    ‖Complex.exp (s*(X:ℂ)) • (horizonPeriodLeadingFrame s (X:ℂ) c)-(d.2,-d.2)‖≤
      (C+H/X)/sqrt R := by
  have hH : 0≤H := (norm_nonneg _).trans hc
  have hcross : ‖c.1*Complex.exp (2*s*(X:ℂ))‖≤(H/X)/sqrt R := by
    rw [norm_mul]
    calc
      _ ≤ H*(1/(R*X)) := mul_le_mul ((norm_fst_le c).trans hc)
        (QNMActualRadial.disk_incoming_decay (by linarith) hX haR hs) (norm_nonneg _) hH
      _ = (H/X)*(1/R) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (QNMActualRadial.inverse_radius_sqrt hR)
        (div_nonneg hH hX.le)).trans_eq (by ring)
  have hdiff : ‖c.2-d.2‖≤C/sqrt R := (norm_snd_le (c-d)).trans he
  rw [positive_weighted_frame]
  have hid : (c.1*Complex.exp (2*s*(X:ℂ))+c.2,c.1*Complex.exp (2*s*(X:ℂ))-c.2)-(d.2,-d.2)=
      (c.1*Complex.exp (2*s*(X:ℂ))+(c.2-d.2),c.1*Complex.exp (2*s*(X:ℂ))-(c.2-d.2)) := by
    apply Prod.ext <;> dsimp only [Prod.fst_sub,Prod.snd_sub] <;> ring
  rw [hid,Prod.norm_def]
  apply max_le
  · exact (norm_add_le _ _).trans ((add_le_add hcross hdiff).trans_eq (by ring))
  · exact (norm_sub_le _ _).trans ((add_le_add hcross hdiff).trans_eq (by ring))

end RWZ.QNMActualHorizon
