import RWZ.NIAHighFrequencyDamping

namespace RWZ.NIAHighFrequency
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology

noncomputable def dominantChannel (X Y : ℝ) : Channel :=
  if 0≤X then (if 0≤Y then .right else .cross)
  else (if 0≤Y then .cross else .left)

noncomputable def endpointRemainder (p : Parity) (X Y ν : ℝ) : ℝ :=
  leadingDensity p ν X Y (spatialBudget X Y)-delayedTerm p (dominantChannel X Y) 0 ν

theorem leading_density_continuous (p : Parity) (X Y T : ℝ) :
    ContinuousOn (fun ν => leadingDensity p ν X Y T) (Ioi 0) := by
  apply ((((delayed_term_continuous p .right (T-X-Y)).add
    (delayed_term_continuous p .cross (T-X+Y))).add
    (delayed_term_continuous p .cross (T+X-Y))).add
    (delayed_term_continuous p .left (T+X+Y))).congr
  intro ν hν
  exact leading_density_delayed_terms p hν.ne' X Y T

theorem leading_density_ge_improper (p : Parity) {a X Y T : ℝ}
    (ha : 0<a) (hT : spatialBudget X Y≤T) :
    ∃ l : ℝ, Tendsto (fun B => ∫ ν in a..B,leadingDensity p ν X Y T) atTop (𝓝 l) := by
  rcases four_delays_le_budget X Y with ⟨h1,h2,h3,h4⟩
  obtain ⟨l1,hl1⟩ := delayed_term_improper p .right ha (show 0≤T-X-Y by linarith)
  obtain ⟨l2,hl2⟩ := delayed_term_improper p .cross ha (show 0≤T-X+Y by linarith)
  obtain ⟨l3,hl3⟩ := delayed_term_improper p .cross ha (show 0≤T+X-Y by linarith)
  obtain ⟨l4,hl4⟩ := delayed_term_improper p .left ha (show 0≤T+X+Y by linarith)
  refine ⟨l1+l2+l3+l4,?_⟩
  apply (((hl1.add hl2).add hl3).add hl4).congr'
  filter_upwards [eventually_ge_atTop a] with B hB
  have hsub : uIcc a B⊆Ioi (0:ℝ) := by
    rw [uIcc_of_le hB]
    exact fun ν hν => ha.trans_le hν.1
  have hi1 := ((delayed_term_continuous p .right (T-X-Y)).mono hsub).intervalIntegrable (μ:=volume)
  have hi2 := ((delayed_term_continuous p .cross (T-X+Y)).mono hsub).intervalIntegrable (μ:=volume)
  have hi3 := ((delayed_term_continuous p .cross (T+X-Y)).mono hsub).intervalIntegrable (μ:=volume)
  have hi4 := ((delayed_term_continuous p .left (T+X+Y)).mono hsub).intervalIntegrable (μ:=volume)
  rw [←intervalIntegral.integral_add hi1 hi2,
    ←intervalIntegral.integral_add (hi1.add hi2) hi3,
    ←intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4]
  apply intervalIntegral.integral_congr
  intro ν hν
  exact (leading_density_delayed_terms p (hsub hν).ne' X Y T).symm

theorem endpoint_remainder_integrable (p : Parity) {a X Y : ℝ}
    (ha : 0<a) (hX : X≠0) (hY : Y≠0) :
    IntegrableOn (endpointRemainder p X Y) (Ioi a) := by
  by_cases hx : 0≤X
  · have hxp : 0<X := lt_of_le_of_ne hx hX.symm
    by_cases hy : 0≤Y
    · have hyp : 0<Y := lt_of_le_of_ne hy hY.symm
      have hbudget : spatialBudget X Y=X+Y := by simp [spatialBudget,abs_of_nonneg hx,abs_of_nonneg hy]
      have hi2 := delayed_term_integrable p .cross ha (show 0<X+Y-X+Y by linarith)
      have hi3 := delayed_term_integrable p .cross ha (show 0<X+Y+X-Y by linarith)
      have hi4 := delayed_term_integrable p .left ha (show 0<X+Y+X+Y by linarith)
      apply ((hi2.add hi3).add hi4).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ν hν
      rw [endpointRemainder,leading_density_delayed_terms p (ha.trans hν).ne',hbudget]
      simp only [dominantChannel,if_pos hx,if_pos hy]
      rw [show X+Y-X-Y=0 by ring]
      simp only [Pi.add_apply]
      ring
    · have hyn : Y<0 := lt_of_not_ge hy
      have hbudget : spatialBudget X Y=X-Y := by simp [spatialBudget,abs_of_nonneg hx,abs_of_neg hyn,sub_eq_add_neg]
      have hi1 := delayed_term_integrable p .right ha (show 0<X-Y-X-Y by linarith)
      have hi3 := delayed_term_integrable p .cross ha (show 0<X-Y+X-Y by linarith)
      have hi4 := delayed_term_integrable p .left ha (show 0<X-Y+X+Y by linarith)
      apply ((hi1.add hi3).add hi4).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ν hν
      rw [endpointRemainder,leading_density_delayed_terms p (ha.trans hν).ne',hbudget]
      simp only [dominantChannel,if_pos hx,if_neg hy]
      rw [show X-Y-X+Y=0 by ring]
      simp only [Pi.add_apply]
      ring
  · have hxn : X<0 := lt_of_not_ge hx
    by_cases hy : 0≤Y
    · have hyp : 0<Y := lt_of_le_of_ne hy hY.symm
      have hbudget : spatialBudget X Y= -X+Y := by simp [spatialBudget,abs_of_neg hxn,abs_of_nonneg hy]
      have hi1 := delayed_term_integrable p .right ha (show 0< -X+Y-X-Y by linarith)
      have hi2 := delayed_term_integrable p .cross ha (show 0< -X+Y-X+Y by linarith)
      have hi4 := delayed_term_integrable p .left ha (show 0< -X+Y+X+Y by linarith)
      apply ((hi1.add hi2).add hi4).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ν hν
      rw [endpointRemainder,leading_density_delayed_terms p (ha.trans hν).ne',hbudget]
      simp only [dominantChannel,if_neg hx,if_pos hy]
      rw [show -X+Y+X-Y=0 by ring]
      simp only [Pi.add_apply]
      ring
    · have hyn : Y<0 := lt_of_not_ge hy
      have hbudget : spatialBudget X Y= -X-Y := by simp [spatialBudget,abs_of_neg hxn,abs_of_neg hyn,sub_eq_add_neg]
      have hi1 := delayed_term_integrable p .right ha (show 0< -X-Y-X-Y by linarith)
      have hi2 := delayed_term_integrable p .cross ha (show 0< -X-Y-X+Y by linarith)
      have hi3 := delayed_term_integrable p .cross ha (show 0< -X-Y+X-Y by linarith)
      apply ((hi1.add hi2).add hi3).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ν hν
      rw [endpointRemainder,leading_density_delayed_terms p (ha.trans hν).ne',hbudget]
      simp only [dominantChannel,if_neg hx,if_neg hy]
      rw [show -X-Y+X+Y=0 by ring]
      simp only [Pi.add_apply]
      ring

theorem leading_density_endpoint_nonabsolute (p : Parity) {a X Y : ℝ}
    (ha : 0<a) (hX : X≠0) (hY : Y≠0) :
    ¬ IntegrableOn (fun ν => leadingDensity p ν X Y (spatialBudget X Y)) (Ioi a) := by
  intro hi
  apply undamped_term_not_integrable p (dominantChannel X Y) ha
  apply (hi.sub (endpoint_remainder_integrable p ha hX hY)).congr
  filter_upwards [] with ν
  simp only [Pi.sub_apply,endpointRemainder]
  ring

end RWZ.NIAHighFrequency
