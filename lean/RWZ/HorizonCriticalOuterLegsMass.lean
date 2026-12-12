import RWZ.HorizonCriticalOuterLegsMajorant

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

theorem horizon_critical_outer_legs_square_integral {a b c : ℝ}
    (hab : a ≤ b) (hne : ∀ t ∈ Icc a b, t ≠ c) :
    (∫ t in a..b, ((t-c)^2)⁻¹) = -(b-c)⁻¹+(a-c)⁻¹ := by
  have hc : ContinuousOn (fun t : ℝ => ((t-c)^2)⁻¹) (Icc a b) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro t ht
    exact pow_ne_zero 2 (sub_ne_zero.mpr (hne t ht))
  have hd (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun x : ℝ => -(x-c)⁻¹) (((t-c)^2)⁻¹) t := by
    have hn := sub_ne_zero.mpr (hne t (by simpa only [uIcc_of_le hab] using ht))
    convert (((hasDerivAt_id t).sub_const c).inv hn).neg using 1
    simp [div_eq_mul_inv]
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc.intervalIntegrable_of_Icc hab)
  simpa only [sub_neg_eq_add] using hi

theorem horizon_critical_outer_legs_actual_mass
    (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ K : ℝ, 0 < K ∧ ∀ h δ : ℝ, 0 < h → h ≤ 1 → 0 < δ → δ ≤ Real.pi →
      (∫ t in (0:ℝ)..Real.pi-δ, ‖horizonPeriodPotential p ell h t‖) ≤ K/δ ∧
      (∫ t in Real.pi+δ..2*Real.pi, ‖horizonPeriodPotential p ell h t‖) ≤ K/δ := by
  obtain ⟨K,hK,hbound⟩ := horizon_critical_outer_legs_actual_pointwise p ell hell
  refine ⟨K,hK,?_⟩
  intro h δ hh hh1 hδ hδπ
  have hc := (horizon_period_potential_continuous p ell hell hh).norm
  have hlo : (0:ℝ) ≤ Real.pi-δ := by linarith
  have hhi : Real.pi+δ ≤ 2*Real.pi := by linarith
  have hnlo : ∀ t ∈ Icc (0:ℝ) (Real.pi-δ), t ≠ Real.pi := by
    intro t ht; linarith [ht.2]
  have hnhi : ∀ t ∈ Icc (Real.pi+δ) (2*Real.pi), t ≠ Real.pi := by
    intro t ht; linarith [ht.1]
  have hint {a b : ℝ} (hab : a ≤ b) (hne : ∀ t ∈ Icc a b, t ≠ Real.pi)
      (hsub : Icc a b ⊆ Icc 0 (2*Real.pi)) :
      (∫ t in a..b, ‖horizonPeriodPotential p ell h t‖) ≤
        K*(-(b-Real.pi)⁻¹+(a-Real.pi)⁻¹) := by
    have hg : ContinuousOn (fun t : ℝ => K*((t-Real.pi)^2)⁻¹) (Icc a b) := by
      apply continuousOn_const.mul
      apply ContinuousOn.inv₀ (by fun_prop)
      intro t ht
      exact pow_ne_zero 2 (sub_ne_zero.mpr (hne t ht))
    calc
      _ ≤ ∫ t in a..b, K*((t-Real.pi)^2)⁻¹ := by
        apply intervalIntegral.integral_mono_on hab (hc.intervalIntegrable _ _)
          (hg.intervalIntegrable_of_Icc hab)
        intro t ht
        simpa only [div_eq_mul_inv] using hbound h t hh hh1 (hsub ht) (hne t ht)
      _ = K*(-(b-Real.pi)⁻¹+(a-Real.pi)⁻¹) := by
        rw [intervalIntegral.integral_const_mul,horizon_critical_outer_legs_square_integral hab hne]
  constructor
  · have hb := hint hlo hnlo (by intro t ht; exact ⟨ht.1,by linarith [ht.2,Real.pi_pos]⟩)
    apply hb.trans
    simp only [sub_sub_cancel_left,zero_sub,inv_neg,neg_neg]
    rw [div_eq_mul_inv]
    have := inv_nonneg.mpr Real.pi_pos.le
    nlinarith only [hK,this]
  · have hb := hint hhi hnhi (by intro t ht; exact ⟨by linarith [ht.1,Real.pi_pos],ht.2⟩)
    apply hb.trans
    have he1 : 2*Real.pi-Real.pi=Real.pi := by ring
    have he2 : Real.pi+δ-Real.pi=δ := by ring
    rw [he1,he2,div_eq_mul_inv]
    have := inv_nonneg.mpr Real.pi_pos.le
    nlinarith only [hK,this]

end RWZ
