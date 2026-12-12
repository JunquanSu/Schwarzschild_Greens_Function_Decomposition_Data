import RWZ.HorizonPeriodLeadingWave

namespace RWZ
open Real Complex Set Filter
open scoped Topology

theorem horizon_period_leading_floquet_dictionary (s : ℂ) :
    horizonPeriodLeadingMu s=horizonFloquetMultiplier s := rfl

/-- Actual physical-state action, all initial columns, both rows. -/
theorem horizon_period_leading_actual_action (ell : ℕ) (hell : 2≤ell)
    {a : ℝ} (ha : 0≤a) :
    ∃ R0 C : ℝ, 0<R0 ∧ 0<C ∧ ∀ R : ℝ, R0≤R → ∀ s : ℂ, ‖s+(R:ℂ)‖≤a →
      ∀ v : RadialState,
      ‖horizonMonodromyOperator .axial ell (1/R) s v-horizonPeriodLeadingPhysical s R v‖≤
        (C/sqrt R)*‖v‖ := by
  obtain ⟨R0,C,hR0,hC,hb⟩ := horizon_period_leading_actual_operator_error ell hell ha
  refine ⟨R0,C,hR0,hC,?_⟩
  intro R hR s hs v
  exact (ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right (hb R hR s hs) (norm_nonneg v))

/-- Complete two-row actual wave-coefficient statement. P is conjugated
before its comparison to (mu*v1,2i*v1+mu^-1*v2). -/
theorem horizon_period_leading_actual_wave_rows (ell : ℕ) (hell : 2≤ell)
    {a : ℝ} (ha : 0≤a) :
    ∃ R0 C : ℝ, 0<R0 ∧ 0<C ∧ ∀ R : ℝ, R0≤R → ∀ s : ℂ, ‖s+(R:ℂ)‖≤a →
      ∀ v : RadialState,
      ‖(horizonPeriodLeadingActualWave ell R s v).1-horizonPeriodLeadingMu s*v.1‖≤
        (C/sqrt R)*‖v‖ ∧
      ‖(horizonPeriodLeadingActualWave ell R s v).2-
        (2*Complex.I*v.1+(horizonPeriodLeadingMu s)⁻¹*v.2)‖≤(C/sqrt R)*‖v‖ := by
  obtain ⟨R0,C,hR0,hC,hb⟩ := horizon_period_leading_actual_wave_error ell hell ha
  refine ⟨R0,C,hR0,hC,?_⟩
  intro R hR s hs v
  have hn := (ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right (hb R hR s hs) (norm_nonneg v))
  have h1 := (norm_fst_le _).trans hn
  have h2 := (norm_snd_le _).trans hn
  simpa only [ContinuousLinearMap.sub_apply,Prod.fst_sub,Prod.snd_sub,
    horizon_period_leading_wave_apply] using And.intro h1 h2

end RWZ
