import RWZ.LowFrequencyBranchFirstSpatialFarState

namespace RWZ.LowFrequencyBranchFirst.SpatialFar
open Set Filter
open scoped Topology

theorem actual_real_rho {x : ℝ} (hx : 0 < x) :
    exteriorAnalyticRho (x:ℂ)=(exteriorRho x:ℂ) := by
  rw [exterior_analytic_rho_right (x:ℂ) hx,exterior_complex_real]

theorem actual_real_inverse_limit :
    Tendsto (fun x : ℝ => ((exteriorRho x:ℂ))⁻¹) atTop (𝓝 0) := by
  simpa only [pow_one,Complex.ofReal_inv,Complex.ofReal_zero,Function.comp_def] using
    Complex.continuous_ofReal.continuousAt.tendsto.comp (static_infinity_rho_inv_limit 1 (by decide))

theorem actual_real_domain_eventually (ell : ℕ) :
    ∀ᶠ x : ℝ in atTop, (x:ℂ) ∈ domain ell := by
  have hn : Tendsto (fun x : ℝ => ‖((exteriorRho x:ℂ))⁻¹‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using actual_real_inverse_limit.norm
  have hz := hn.eventually_lt_const (one_div_pos.mpr (growth_pos ell))
  filter_upwards [eventually_gt_atTop (0:ℝ),hz] with x hx hnorm
  change 0 < (x:ℂ).re ∧ _
  refine ⟨hx,?_⟩
  simpa only [actual_real_rho hx] using hnorm

theorem actual_real_unit_limit (ell : ℕ) (hell : 2 ≤ ell) :
    Tendsto (fun x : ℝ => (exteriorRho x:ℂ)^ell*value ell (x:ℂ)) atTop (𝓝 1) := by
  have hp := ((actual_profile_analytic ell hell 0 (by
    rw [Metric.mem_ball,dist_self];exact one_div_pos.mpr (growth_pos ell))).continuousAt.tendsto).comp
      actual_real_inverse_limit
  rw [actual_profile_zero ell hell] at hp
  apply hp.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  dsimp only [value,radialValue]
  rw [actual_real_rho hx]
  have hr : (exteriorRho x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (by
    have h := exterior_rho_gt_one x;linarith))
  exact (mul_div_cancel₀ _ (pow_ne_zero _ hr)).symm

theorem actual_real_value_decay (ell : ℕ) (hell : 2 ≤ ell) :
    Tendsto (fun x : ℝ => value ell (x:ℂ)) atTop (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => ((exteriorRho x:ℂ)^ell)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow,zero_pow (by omega : ell ≠ 0)] using actual_real_inverse_limit.pow ell
  have h := (actual_real_unit_limit ell hell).mul hi
  simp only [mul_zero] at h
  apply h.congr'
  exact Eventually.of_forall (fun x => by
    have hr : (exteriorRho x:ℂ)^ell ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
      (ne_of_gt (lt_trans zero_lt_one (exterior_rho_gt_one x))))
    dsimp only
    rw [mul_comm ((exteriorRho x:ℂ)^ell),mul_inv_cancel_right₀ hr])

theorem actual_real_first_decay (ell : ℕ) (hell : 2 ≤ ell) :
    Tendsto (fun x : ℝ => first ell (x:ℂ)) atTop (𝓝 0) := by
  have hm : (0:ℂ) ∈ Metric.ball (0:ℂ) (seriesRadius ell) := by
    rw [Metric.mem_ball,dist_self];exact one_div_pos.mpr (growth_pos ell)
  have hp := ((actual_profile_analytic ell hell _ hm).continuousAt.tendsto).comp actual_real_inverse_limit
  have hp1 := (((actual_profile_analytic ell hell).deriv _ hm).continuousAt.tendsto).comp actual_real_inverse_limit
  have hi := actual_real_inverse_limit.pow (ell+1)
  have hc : Tendsto (fun x : ℝ => 1-((exteriorRho x:ℂ))⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub actual_real_inverse_limit
  have h := hc.mul ((((tendsto_const_nhds (x:=(ell:ℂ))).mul hp).add (actual_real_inverse_limit.mul hp1)).neg.mul hi)
  simp only [zero_pow (by omega : ell+1 ≠ 0),mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  dsimp only [first,radialFirst,lowFrequencyAmplitudeF]
  rw [actual_real_rho hx]
  simp only [one_div,div_eq_mul_inv,inv_pow,one_mul,Function.comp_apply]

end RWZ.LowFrequencyBranchFirst.SpatialFar
