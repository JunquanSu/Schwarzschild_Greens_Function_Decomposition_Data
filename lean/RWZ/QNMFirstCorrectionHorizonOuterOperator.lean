import RWZ.QNMFirstCorrectionHorizonOuter

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter MeasureTheory
open scoped Topology

theorem horizon_fixed_outer_column_error
    (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (a : ℝ) (ha : 0 ≤ a) {δ : ℝ} (hδ : 0<δ) (hδπ : δ≤Real.pi) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R α : ℝ) (s σ : ℂ),
      horizonCriticalOuterLegCutoff a ≤ R → ‖s+(R:ℂ)‖ ≤ a →
      (α=0 ∨ α=Real.pi+δ) → (σ=1 ∨ σ=-1) →
      ∀ T : ℝ, 0 ≤ T → T ≤ Real.pi-δ →
      ‖(horizonCriticalOuterLegFlow p ell (1/R) α s T-
          horizonCriticalOuterLegFree s T) (1,σ)‖ ≤ C/R := by
  obtain ⟨C,hC,hb⟩ := horizon_fixed_outer_unit_error p ell hell a ha hδ hδπ
  refine ⟨Real.exp (a*Real.pi)*C,by positivity,?_⟩
  intro R α s σ hR hs hα hσ T hT hTlen
  obtain ⟨hR1,_,_,him⟩ := horizon_critical_outer_leg_disk ha hR hs
  have hTπ : T≤Real.pi := by linarith only [hTlen,hδ]
  have hk : |(σ*(Complex.I*s)).re| ≤ a := by
    rcases hσ with rfl | rfl <;> simpa [Complex.mul_re,abs_neg] using him
  have hphase := ExteriorMatchingEndpoint.free_phase_bound ha hk hT hTπ
  obtain ⟨h1,h2⟩ := hb R α s σ hR hs hα hσ T hT hTlen
  have hr1 := horizon_critical_outer_leg_relative_to_absolute (Complex.exp_ne_zero _) h1 hphase
  have hr2 := horizon_critical_outer_leg_relative_to_absolute (Complex.exp_ne_zero _) h2 hphase
  have hσ2 : σ*σ=1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσn : ‖σ‖=1 := by rcases hσ with rfl | rfl <;> norm_num
  have he : ‖(horizonCriticalOuterLegFlow p ell (1/R) α s T (1,σ)).2-
      σ*Complex.exp ((σ*(Complex.I*s))*(T:ℂ))‖ =
      ‖σ*(horizonCriticalOuterLegFlow p ell (1/R) α s T (1,σ)).2-
        Complex.exp ((σ*(Complex.I*s))*(T:ℂ))‖ := by
    have hid : (horizonCriticalOuterLegFlow p ell (1/R) α s T (1,σ)).2-
        σ*Complex.exp ((σ*(Complex.I*s))*(T:ℂ)) =
        σ*(σ*(horizonCriticalOuterLegFlow p ell (1/R) α s T (1,σ)).2-
          Complex.exp ((σ*(Complex.I*s))*(T:ℂ))) := by
      rw [mul_sub,←mul_assoc σ σ,hσ2,one_mul]
    rw [hid,norm_mul,hσn,one_mul]
  change max ‖_‖ ‖_‖ ≤ _
  simp only [ContinuousLinearMap.sub_apply,horizon_critical_outer_leg_free_column s σ T hσ,
    Prod.fst_sub,Prod.snd_sub,Prod.fst,Prod.snd]
  rw [he]
  exact (max_le hr1 hr2).trans_eq (by ring)

theorem horizon_fixed_outer_operator_error
    (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (a : ℝ) (ha : 0 ≤ a) {δ : ℝ} (hδ : 0<δ) (hδπ : δ≤Real.pi) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R α : ℝ) (s : ℂ),
      horizonCriticalOuterLegCutoff a ≤ R → ‖s+(R:ℂ)‖ ≤ a →
      (α=0 ∨ α=Real.pi+δ) → ∀ T : ℝ,
      0 ≤ T → T ≤ Real.pi-δ →
      ‖horizonCriticalOuterLegFlow p ell (1/R) α s T-
          horizonCriticalOuterLegFree s T‖ ≤ C/R := by
  obtain ⟨C,hC,hb⟩ := horizon_fixed_outer_column_error p ell hell a ha hδ hδπ
  refine ⟨2*C,by positivity,?_⟩
  intro R α s hR hs hα T hT hTlen
  have hRp : 0<R := zero_lt_one.trans_le (horizon_critical_outer_leg_disk ha hR hs).1
  exact (horizon_critical_outer_leg_opnorm_from_columns _ (by positivity)
    (hb R α s 1 hR hs hα (Or.inl rfl) T hT hTlen)
    (hb R α s (-1) hR hs hα (Or.inr rfl) T hT hTlen)).trans_eq (by ring)


end RWZ.QNMFirstCorrection
