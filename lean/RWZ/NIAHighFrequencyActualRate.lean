import RWZ.NIAHighFrequencyPhysical
import RWZ.QNMActualHorizon

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter Metric GreenKernel
open scoped Topology ComplexConjugate

theorem phase_outgoing_target (s : ℂ) :
    normalizingPhase s*QNMActualHorizon.outgoingTarget s=1 := by
  simpa only [QNMActualHorizon.outgoingTarget,horizon_period_leading_floquet_dictionary,div_eq_mul_inv]
    using normalizing_phase_positive_model s

/-- Actual fixed-position weighted horizon value, including ALL high
real lattice points. Both sides consume the frozen actual two-row disk
construction; no rate, canonical nonresonance or sine clearance is input. -/
theorem actual_rw_weighted_horizon (ell : ℕ) (hell : 2≤ell) {X : ℝ} (hX : X≠0) :
    ∃ ν0 C : ℝ, 0<ν0 ∧ 0<C ∧ ∀ ν : ℝ, ν0≤ν →
      ‖(spatialWeight ν X:ℂ)*normalizedH .axial ell hell ν X (-(ν:ℂ))-
        (dominantWave .axial X (2*Real.pi*ν):ℂ)‖≤C/Real.sqrt ν := by
  rcases lt_or_gt_of_ne hX with hx | hx
  · obtain ⟨R0,C,hR0,hC,hb⟩ := QNMActualHorizon.actual_negative_rows ell hell (a:=1) (by norm_num) hx
    refine ⟨max R0 1,C,lt_of_lt_of_le hR0 (le_max_left _ _),hC,?_⟩
    intro ν hν
    have hn1 : 1≤ν := (le_max_right _ _).trans hν
    have hn : 0<ν := zero_lt_one.trans_le hn1
    have he := (hb ν ((le_max_left _ _).trans hν) (-(ν:ℂ)) (by simp)).1
    have hw : (spatialWeight ν X:ℂ)=Complex.exp (-(-(ν:ℂ))*(X:ℂ)) := by
      unfold spatialWeight
      rw [Complex.ofReal_exp]
      congr 1
      rw [abs_of_neg hx]
      push_cast
      ring
    have ht : normalizingPhase (-(ν:ℂ))*QNMActualHorizon.incomingTarget (-(ν:ℂ))=
        (dominantWave .axial X (2*Real.pi*ν):ℂ) := by
      rw [QNMActualHorizon.target_factor,normalizing_phase_factor]
      simp [dominantWave,not_le.mpr hx]
    rw [←ht,hw,normalizedH,
      show Complex.exp (-(-(ν:ℂ))*(X:ℂ))*
          (normalizingPhase (-(ν:ℂ))*(PhysicalIncidenceProjector.hatState .axial ell hell ν X (-(ν:ℂ))).1)-
          normalizingPhase (-(ν:ℂ))*QNMActualHorizon.incomingTarget (-(ν:ℂ))=
        normalizingPhase (-(ν:ℂ))*(Complex.exp (-(-(ν:ℂ))*(X:ℂ))*
          (PhysicalIncidenceProjector.hatState .axial ell hell ν X (-(ν:ℂ))).1-
            QNMActualHorizon.incomingTarget (-(ν:ℂ))) by ring,
      norm_mul,normalizing_phase_norm]
    exact (mul_le_mul_of_nonneg_left he (by norm_num)).trans
      (by nlinarith [div_nonneg hC.le (Real.sqrt_nonneg ν)])
  · obtain ⟨R0,C,hR0,hC,hb⟩ := QNMActualHorizon.actual_positive_rows ell hell (a:=1) (by norm_num) hx
    refine ⟨max R0 1,C,lt_of_lt_of_le hR0 (le_max_left _ _),hC,?_⟩
    intro ν hν
    have he := (hb ν ((le_max_left _ _).trans hν) (-(ν:ℂ)) (by simp)).1
    have hw : (spatialWeight ν X:ℂ)=Complex.exp ((-(ν:ℂ))*(X:ℂ)) := by
      unfold spatialWeight
      rw [Complex.ofReal_exp]
      congr 1
      rw [abs_of_pos hx]
      push_cast
      ring
    have ht : normalizingPhase (-(ν:ℂ))*QNMActualHorizon.outgoingTarget (-(ν:ℂ))=
        (dominantWave .axial X (2*Real.pi*ν):ℂ) := by
      rw [phase_outgoing_target]
      simp [dominantWave,hx.le,RightJost.piaEndpointParityPhase]
    rw [←ht,hw,normalizedH,
      show Complex.exp ((-(ν:ℂ))*(X:ℂ))*
          (normalizingPhase (-(ν:ℂ))*(PhysicalIncidenceProjector.hatState .axial ell hell ν X (-(ν:ℂ))).1)-
          normalizingPhase (-(ν:ℂ))*QNMActualHorizon.outgoingTarget (-(ν:ℂ))=
        normalizingPhase (-(ν:ℂ))*(Complex.exp ((-(ν:ℂ))*(X:ℂ))*
          (PhysicalIncidenceProjector.hatState .axial ell hell ν X (-(ν:ℂ))).1-
            QNMActualHorizon.outgoingTarget (-(ν:ℂ))) by ring,
      norm_mul,normalizing_phase_norm]
    exact (mul_le_mul_of_nonneg_left he (by norm_num)).trans
      (by nlinarith [div_nonneg hC.le (Real.sqrt_nonneg ν)])

/-- ACTUAL full RW cut density rate, uniform over EVERY high real
frequency and every real T. The only inputs are the physical ell and fixed
nonzero observers. Actual qN, inverse incidence and horizon state estimates
are substituted internally from their READY sources. -/
theorem actual_rw_density_rate (ell : ℕ) (hell : 2≤ell) {X Y : ℝ} (hX : X≠0) (hY : Y≠0) :
    ∃ ν0 C : ℝ, 0<ν0 ∧ 0<C ∧ ∀ ν : ℝ, ν0≤ν → ∀ T : ℝ,
      ‖actualTimeDensity .axial ell hell ν X Y T-dominantTimeModel .axial ν X Y T‖≤
        C/(ν*Real.sqrt ν)*Real.exp (-ν*(T-spatialBudget X Y)) := by
  obtain ⟨νx,Cx,hνx,hCx,hx⟩ := actual_rw_weighted_horizon ell hell hX
  obtain ⟨νy,Cy,hνy,hCy,hy⟩ := actual_rw_weighted_horizon ell hell hY
  exact density_error_of_weighted_horizon ell hell (νH:=max νx νy) hCx.le hCy.le
    (fun ν hν => hx ν ((le_max_left _ _).trans hν))
    (fun ν hν => hy ν ((le_max_right _ _).trans hν))

end RWZ.NIAHighFrequency
