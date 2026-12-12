import RWZ.LowFrequencyBranchFirstFarContinuity

namespace RWZ.LowFrequencyBranchFirst.Far
open Set Filter MeasureTheory intervalIntegral ExteriorJost
open scoped Topology

/-- Exact logarithmic tail used to integrate the actual nonzero-frequency
kernel comparison error. Positivity and ordinary L1 are proved, not
inferred from the assigned value of a nonintegrable Bochner integral. -/
theorem log_weight_square_tail {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) :
    IntegrableOn (fun u : ℝ => (L+Real.log (1+u))/(1+u)^2) (Ioi T) ∧
      (∫ u : ℝ in Ioi T,(L+Real.log (1+u))/(1+u)^2)=
        (L+Real.log (1+T)+1)/(1+T) := by
  have hd (u : ℝ) (hu : u ∈ Ici T) :
      HasDerivAt (fun u : ℝ => -(L+Real.log (1+u)+1)/(1+u))
        ((L+Real.log (1+u))/(1+u)^2) u := by
    have hu0 : 0 ≤ u := hT.trans hu
    have hn : 1+u ≠ 0 := by linarith
    have hx : HasDerivAt (fun a : ℝ => 1+a) 1 u := by simpa using (hasDerivAt_id u).const_add (1:ℝ)
    apply (((((hx.log hn).const_add L).add_const 1).neg).div hx hn).congr_deriv
    field_simp [hn]
    ring
  have hp (u : ℝ) (hu : u ∈ Ioi T) : 0 ≤ (L+Real.log (1+u))/(1+u)^2 := by
    have hu0 : 0 ≤ u := hT.trans hu.le
    have hlog : 0 ≤ Real.log (1+u) := Real.log_nonneg (by linarith)
    positivity
  have htop : Tendsto (fun u : ℝ => 1+u) atTop atTop :=
    tendsto_atTop_add_const_left atTop (1:ℝ) tendsto_id
  have hlog : Tendsto (fun u : ℝ => Real.log (1+u)/(1+u)) atTop (𝓝 0) := by
    have hh := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp htop
    simpa only [pow_one,one_mul,add_zero] using hh
  have hconst : Tendsto (fun u : ℝ => (L+1)/(1+u)) atTop (𝓝 0) := by
    simpa only [mul_zero,div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp htop).const_mul (L+1)
  have hlim : Tendsto (fun u : ℝ => -(L+Real.log (1+u)+1)/(1+u)) atTop (𝓝 0) := by
    convert (hconst.add hlog).neg using 1
    · funext u
      ring
    · ring
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hlim,?_⟩
  have hh := integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hlim
  simpa only [zero_sub,neg_div,neg_neg] using hh

theorem log_weight_cube_tail {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) :
    IntegrableOn (fun u : ℝ => (L+Real.log (1+u))/(1+u)^3) (Ioi T) ∧
      (∫ u : ℝ in Ioi T,(L+Real.log (1+u))/(1+u)^3) ≤
        (L+Real.log (1+T)+1)/(1+T)^2 := by
  have hs := log_weight_square_tail hL hT
  let W := fun u : ℝ => (1/(1+T))*((L+Real.log (1+u))/(1+u)^2)
  have hw : IntegrableOn W (Ioi T) := hs.1.const_mul (1/(1+T))
  have hc : ContinuousOn (fun u : ℝ => (L+Real.log (1+u))/(1+u)^3) (Ioi T) := by
    apply (continuousOn_const.add ((continuous_const.add continuous_id).continuousOn.log ?_)).div
      ((continuous_const.add continuous_id).pow 3).continuousOn ?_
    · intro u hu
      have hu0 : 0 ≤ u := hT.trans hu.le
      change 1+u ≠ 0
      linarith
    · intro u hu
      apply pow_ne_zero
      have hu0 : 0 ≤ u := hT.trans hu.le
      change 1+u ≠ 0
      linarith
  have hb : ∀ᵐ u : ℝ ∂volume.restrict (Ioi T),
      ‖(L+Real.log (1+u))/(1+u)^3‖ ≤ W u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hTu : T ≤ u := hu.le
    have hu0 : 0 ≤ u := hT.trans hTu
    have hp : 0 ≤ L+Real.log (1+u) := add_nonneg hL (Real.log_nonneg (by linarith))
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    change (L+Real.log (1+u))/(1+u)^3 ≤ (1/(1+T))*((L+Real.log (1+u))/(1+u)^2)
    calc
      _ = (1/(1+u))*((L+Real.log (1+u))/(1+u)^2) := by
        field_simp [show 1+u ≠ 0 by linarith]
        left
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (by linarith : 0 < 1+T) (by linarith)) (by positivity)
  have hi := hw.mono' (hc.aestronglyMeasurable measurableSet_Ioi) hb
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ u : ℝ in Ioi T,W u := integral_mono_ae hi hw (hb.mono (fun u hu => (le_abs_self _).trans hu))
    _ = _ := by
      change (∫ u : ℝ in Ioi T,(1/(1+T))*((L+Real.log (1+u))/(1+u)^2))=_
      rw [MeasureTheory.integral_const_mul,hs.2]
      field_simp [show 1+T ≠ 0 by linarith]
      left
      ring

end RWZ.LowFrequencyBranchFirst.Far
