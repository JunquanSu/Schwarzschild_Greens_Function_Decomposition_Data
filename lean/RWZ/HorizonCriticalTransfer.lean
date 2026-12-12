import RWZ.HorizonCriticalTransferPhase

/-! Actual axial/RW horizon critical INNER interval. This facade does not
assert a full period, canonical H-entry, N1, or a whole-circle theorem. -/
namespace RWZ
open Real Complex Set Filter
open scoped Topology

/-- Explicit BOTH-row form of the unconditional actual inner estimate. -/
theorem horizon_critical_transfer_actual_two_rows (ell : ℕ) (hell : 2≤ell)
    {a : ℝ} (ha : 0≤a) :
    ∃ R0 C : ℝ, 0<R0 ∧ 0<C ∧ ∀ R : ℝ, R0≤R → ∀ s : ℂ, ‖s+(R:ℂ)‖≤a → ∀ v : RadialState,
      ‖(horizonCriticalInnerOperator ell R s v).1-(horizonCriticalTransferLeadingOperator s R v).1‖≤
        (C/sqrt R)*‖v‖ ∧
      ‖(horizonCriticalInnerOperator ell R s v).2-(horizonCriticalTransferLeadingOperator s R v).2‖≤
        (C/sqrt R)*‖v‖ := by
  obtain ⟨R0,C,hR0,hC,hb⟩ := horizon_critical_transfer_actual_action_error ell hell ha
  refine ⟨R0,C,hR0,hC,?_⟩
  intro R hR s hs v
  exact ⟨(norm_fst_le _).trans (hb R hR s hs v),(norm_snd_le _).trans (hb R hR s hs v)⟩

end RWZ
