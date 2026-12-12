import RWZ.NIAHighFrequencyParityIncidence

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter Metric GreenKernel
open scoped Topology ComplexConjugate

theorem normalizing_phase_error (ν : ℝ) {u v : ℂ} {C : ℝ} (hC : 0≤C)
    (he : ‖u-v‖≤C/Real.sqrt ν) :
    ‖normalizingPhase (-(ν:ℂ))*u-normalizingPhase (-(ν:ℂ))*v‖≤C/Real.sqrt ν := by
  rw [←mul_sub,norm_mul,normalizing_phase_norm]
  exact (mul_le_mul_of_nonneg_left he (by norm_num)).trans
    (by nlinarith [div_nonneg hC (Real.sqrt_nonneg ν)])

/-- SAME actual RW derivative/s row has the leading target of the
Zerilli value row. The minus sign at positive X is derived from the actual
second row, not guessed from the value-only asymptotic. -/
theorem actual_rw_weighted_first (ell : ℕ) (hell : 2≤ell) {X : ℝ} (hX : X≠0) :
    ∃ ν0 C : ℝ, 0<ν0 ∧ 0<C ∧ ∀ ν : ℝ, ν0≤ν →
      ‖(spatialWeight ν X:ℂ)*(normalizedHX .axial ell hell ν X (-(ν:ℂ))/(-(ν:ℂ)))-
        (dominantWave .polar X (2*Real.pi*ν):ℂ)‖≤C/Real.sqrt ν := by
  rcases lt_or_gt_of_ne hX with hx | hx
  · obtain ⟨R0,C,hR0,hC,hb⟩ := QNMActualHorizon.actual_negative_rows ell hell (a:=1) (by norm_num) hx
    refine ⟨R0,C,hR0,hC,?_⟩
    intro ν hν
    have he := (hb ν hν (-(ν:ℂ)) (by simp)).2
    have hw : (spatialWeight ν X:ℂ)=Complex.exp (-(-(ν:ℂ))*(X:ℂ)) := by
      unfold spatialWeight
      rw [Complex.ofReal_exp]
      congr 1
      rw [abs_of_neg hx]
      push_cast
      ring
    have ht : normalizingPhase (-(ν:ℂ))*QNMActualHorizon.incomingTarget (-(ν:ℂ))=
        (dominantWave .polar X (2*Real.pi*ν):ℂ) := by
      rw [QNMActualHorizon.target_factor,normalizing_phase_factor]
      simp [dominantWave,not_le.mpr hx]
    have herr := normalizing_phase_error ν hC.le he
    rw [←ht,hw]
    convert herr using 1
    congr 1
    unfold normalizedHX
    ring
  · obtain ⟨R0,C,hR0,hC,hb⟩ := QNMActualHorizon.actual_positive_rows ell hell (a:=1) (by norm_num) hx
    refine ⟨R0,C,hR0,hC,?_⟩
    intro ν hν
    have he := (hb ν hν (-(ν:ℂ)) (by simp)).2
    have hw : (spatialWeight ν X:ℂ)=Complex.exp ((-(ν:ℂ))*(X:ℂ)) := by
      unfold spatialWeight
      rw [Complex.ofReal_exp]
      congr 1
      rw [abs_of_pos hx]
      push_cast
      ring
    have ht : normalizingPhase (-(ν:ℂ))*(-QNMActualHorizon.outgoingTarget (-(ν:ℂ)))=
        (dominantWave .polar X (2*Real.pi*ν):ℂ) := by
      rw [mul_neg,phase_outgoing_target]
      simp [dominantWave,hx.le,RightJost.piaEndpointParityPhase]
    have he' : ‖Complex.exp ((-(ν:ℂ))*(X:ℂ))*
        ((PhysicalIncidenceProjector.hatState .axial ell hell ν X (-(ν:ℂ))).2/(-(ν:ℂ)))-
          (-QNMActualHorizon.outgoingTarget (-(ν:ℂ)))‖≤C/Real.sqrt ν := by
      simpa only [sub_neg_eq_add] using he
    have herr := normalizing_phase_error ν hC.le he'
    rw [←ht,hw]
    convert herr using 1
    congr 1
    unfold normalizedHX
    ring

end RWZ.NIAHighFrequency
