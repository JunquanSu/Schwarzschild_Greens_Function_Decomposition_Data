import RWZ.PhysicalOriginFrequencyPrimitive

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem physical_origin_frequency_reduction_derivative (L : ℝ) (ν0 ζ ρ : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1))
    (hρ : ‖ρ‖ < physicalOriginFrequencyRadius L ν0 A) (hs : ρ ∈ Complex.slitPlane) :
    HasDerivAt (originSingularReduction L ζ) (originSingularFactor L ζ ρ/ρ^5) ρ := by
  have h0 := Complex.slitPlane_ne_zero hs
  have hi := (hasDerivAt_id ρ).inv h0
  have hP := physical_origin_frequency_primitive_derivative L ν0 ζ ρ A hA hζ hρ
  have hh := ((((((hi.pow 4).div_const 4).sub
    (((hi.pow 3).const_mul (originSingularCoefficient L ζ 1)).div_const 3)).sub
    (((hi.pow 2).const_mul (originSingularCoefficient L ζ 2)).div_const 2)).sub
    (hi.const_mul (originSingularCoefficient L ζ 3))).add
    ((Complex.hasDerivAt_log hs).const_mul (originSingularCoefficient L ζ 4))).add hP
  apply hh.congr_deriv
  rw [origin_singular_factor_taylor_identity]
  dsimp only [id_eq]
  ring_nf
  field_simp [h0]
  ring

theorem physical_origin_frequency_singular_derivative (L : ℝ) (ν0 ζ ρ : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1))
    (hρ : ‖ρ‖ < physicalOriginFrequencyRadius L ν0 A) (hs : ρ ∈ Complex.slitPlane) :
    HasDerivAt (originSingularPhysical L ζ)
      (4*(deriv (originRegularPhysical L ζ) ρ*originSingularReduction L ζ ρ+
        originRegularPhysical L ζ ρ*(originSingularFactor L ζ ρ/ρ^5))) ρ := by
  have hc := physical_origin_frequency_radius_small L ν0 ρ A hρ.le
  have hK := physical_origin_frequency_scale_bound L ν0 ζ A hA hζ
  have hF := origin_regular_physical_analytic L ζ ρ
    ((mul_le_mul_of_nonneg_right hK (norm_nonneg ρ)).trans_lt (by linarith))
  exact (hF.differentiableAt.hasDerivAt.mul
    (physical_origin_frequency_reduction_derivative L ν0 ζ ρ A hA hζ hρ hs)).const_mul 4

/-- The actual physical ordered basis has W_X=4 throughout a proved
common radial disk for the whole enlarged frequency disk. -/
theorem physical_origin_frequency_wronskian (L : ℝ) (ν0 ζ ρ : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1))
    (hρ : ‖ρ‖ < physicalOriginFrequencyRadius L ν0 A) (hs : ρ ∈ Complex.slitPlane) :
    wronskian (originRegularPhysical L ζ ρ) (originRegularXState L ζ ρ)
      (originSingularPhysical L ζ ρ) (originSingularXState L ζ ρ) = 4 := by
  have h0 := Complex.slitPlane_ne_zero hs
  have hc := physical_origin_frequency_radius_small L ν0 ρ A hρ.le
  have hg := (physical_origin_frequency_regular_nonzero L ν0 ζ ρ A hA hζ hc).2
  have hM := physical_origin_frequency_scale_ge_one L ν0 A
  have hr : ‖ρ‖ < 1/4 := by nlinarith [norm_nonneg ρ]
  have h1 : ρ-1 ≠ 0 := by
    intro hh
    rw [sub_eq_zero.mp hh,norm_one] at hr
    norm_num at hr
  have hS := physical_origin_frequency_singular_derivative L ν0 ζ ρ A hA hζ hρ hs
  have he : wronskian (originRegularPhysical L ζ ρ) (originRegularXState L ζ ρ)
      (originSingularPhysical L ζ ρ) (originSingularXState L ζ ρ) =
      4*((ρ-1)/ρ)*(originRegularPhysical L ζ ρ)^2*(originSingularFactor L ζ ρ/ρ^5) := by
    unfold wronskian originSingularXState originRegularXState
    rw [hS.deriv]
    unfold originSingularPhysical
    ring
  rw [he]
  unfold originRegularPhysical originSingularFactor
  simp only [div_eq_mul_inv,one_mul,mul_inv_rev,←inv_pow]
  have hzpow : ρ^6*(ρ⁻¹)^6 = 1 := by rw [←mul_pow,mul_inv_cancel₀ h0,one_pow]
  have hgpow : (originRegularSum L ζ ρ)^2*((originRegularSum L ζ ρ)⁻¹)^2 = 1 := by
    rw [←mul_pow,mul_inv_cancel₀ hg,one_pow]
  calc
    _ = 4*(ρ^6*(ρ⁻¹)^6)*((ρ-1)*(ρ-1)⁻¹)*
        ((originRegularSum L ζ ρ)^2*((originRegularSum L ζ ρ)⁻¹)^2) := by ring
    _ = 4 := by rw [hzpow,mul_inv_cancel₀ h1,hgpow]; ring

theorem physical_origin_frequency_singular_state_identity (L : ℝ) (ν0 ζ ρ : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1))
    (hρ : ‖ρ‖ < physicalOriginFrequencyRadius L ν0 A) (hs : ρ ∈ Complex.slitPlane) :
    originSingularXState L ζ ρ =
      (4+originSingularPhysical L ζ ρ*originRegularXState L ζ ρ)/originRegularPhysical L ζ ρ := by
  have hg := (physical_origin_frequency_regular_nonzero L ν0 ζ ρ A hA hζ
    (physical_origin_frequency_radius_small L ν0 ρ A hρ.le)).2
  have hF : originRegularPhysical L ζ ρ ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 (Complex.slitPlane_ne_zero hs)) hg
  apply (eq_div_iff hF).mpr
  have hw := physical_origin_frequency_wronskian L ν0 ζ ρ A hA hζ hρ hs
  unfold wronskian at hw
  linear_combination hw

/-- BOTH ordinary state rows of the actual singular physical solution
are holomorphic in frequency on the whole closed disk. -/
theorem physical_origin_frequency_singular_xstate (L : ℝ) (ν0 ρ : ℂ) (A : ℝ) (hA : 0 ≤ A)
    (hρ : ‖ρ‖ < physicalOriginFrequencyRadius L ν0 A) (hs : ρ ∈ Complex.slitPlane) :
    AnalyticOnNhd ℂ (fun ζ => originSingularXState L ζ ρ) (closedBall ν0 A) := by
  have hc := physical_origin_frequency_radius_small L ν0 ρ A hρ.le
  have h0 := Complex.slitPlane_ne_zero hs
  intro ζ hζ
  have hF := physical_origin_frequency_regular L ν0 ρ A hA (by linarith) ζ hζ
  have hS := physical_origin_frequency_singular L ν0 ρ A hA hρ ζ hζ
  have hX := physical_origin_frequency_xstate L ν0 ρ A hA (by linarith) h0 ζ hζ
  have hg := (physical_origin_frequency_regular_nonzero L ν0 ζ ρ A hA
    (closedBall_subset_closedBall (by linarith : A ≤ A+1) hζ) hc).2
  have hFn : originRegularPhysical L ζ ρ ≠ 0 := mul_ne_zero (pow_ne_zero 3 h0) hg
  have hR : AnalyticAt ℂ (fun η => (4+originSingularPhysical L η ρ*originRegularXState L η ρ)/
      originRegularPhysical L η ρ) ζ := (analyticAt_const.add (hS.mul hX)).div hF hFn
  have he : (fun η => originSingularXState L η ρ) =ᶠ[𝓝 ζ]
      (fun η => (4+originSingularPhysical L η ρ*originRegularXState L η ρ)/
        originRegularPhysical L η ρ) := by
    have ho : ζ ∈ ball ν0 (A+1) := closedBall_subset_ball (by linarith) hζ
    filter_upwards [isOpen_ball.eventually_mem ho] with η hη
    exact physical_origin_frequency_singular_state_identity L ν0 η ρ A hA
      (ball_subset_closedBall hη) hρ hs
  exact (analyticAt_congr he).mpr hR

end RWZ
