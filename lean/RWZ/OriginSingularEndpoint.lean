import RWZ.OriginSingularEquation
import RWZ.BesselMatchAmplitude

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem origin_singular_slit_nontrivial : NeBot (𝓝[Complex.slitPlane] (0:ℂ)) := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  rw [Metric.mem_closure_iff]
  intro ε hε
  refine ⟨((ε/2:ℝ):ℂ),?_,?_⟩
  · left
    simpa only [Complex.ofReal_re] using (half_pos hε)
  · rw [dist_zero_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hε)]
    linarith

theorem origin_singular_log_weight_limit :
    Tendsto (fun z : ℂ => z^4*Complex.log z) (𝓝[Complex.slitPlane] 0) (𝓝 0) := by
  have ht : Tendsto (fun z : ℂ => (1+π)*‖z‖^2) (𝓝[Complex.slitPlane] 0) (𝓝 0) := by
    simpa using (show Continuous (fun z : ℂ => (1+π)*‖z‖^2) by fun_prop).continuousAt.tendsto.mono_left
      (show 𝓝[Complex.slitPlane] (0:ℂ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  apply squeeze_zero_norm' _ ht
  filter_upwards [self_mem_nhdsWithin,
    (continuous_norm.continuousAt.eventually_lt_const (by norm_num : ‖(0:ℂ)‖ < 1)).filter_mono
      nhdsWithin_le_nhds] with z hs hz
  have hb := bessel_match_log_weight hs hz.le
  rw [norm_mul,norm_pow]
  have hh := mul_le_mul_of_nonneg_left hb (sq_nonneg ‖z‖)
  nlinarith only [hh]

noncomputable def originSingularScaledRegularPart (L : ℝ) (ν z : ℂ) : ℂ :=
  1-4*originSingularCoefficient L ν 1*z/3-2*originSingularCoefficient L ν 2*z^2-
    4*originSingularCoefficient L ν 3*z^3+4*z^4*originSingularAnalyticPrimitive L ν z

theorem origin_singular_scaled_identity (L : ℝ) (ν z : ℂ) (h0 : z ≠ 0) :
    z*originSingularPhysical L ν z = originRegularSum L ν z*
      (originSingularScaledRegularPart L ν z+4*originSingularCoefficient L ν 4*(z^4*Complex.log z)) := by
  unfold originSingularPhysical originRegularPhysical originSingularReduction originSingularScaledRegularPart
  ring_nf
  field_simp [h0]
  ring

theorem origin_singular_value_unit (L : ℝ) (ν : ℂ) :
    Tendsto (fun z : ℂ => z*originSingularPhysical L ν z) (𝓝[Complex.slitPlane] 0) (𝓝 1) := by
  have hg : Tendsto (originRegularSum L ν) (𝓝[Complex.slitPlane] 0) (𝓝 1) := by
    simpa only [origin_regular_sum_zero] using
      (origin_regular_sum_analytic L ν 0 (by simp)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hP := (origin_singular_primitive_analytic L ν).continuousAt
  have hc : ContinuousAt (originSingularScaledRegularPart L ν) 0 := by
    unfold originSingularScaledRegularPart
    fun_prop
  have hr : Tendsto (originSingularScaledRegularPart L ν) (𝓝[Complex.slitPlane] 0) (𝓝 1) := by
    simpa only [originSingularScaledRegularPart,zero_mul,mul_zero,zero_div,sub_zero,add_zero,
      zero_pow (by norm_num : (2:ℕ)≠0),zero_pow (by norm_num : (3:ℕ)≠0),
      zero_pow (by norm_num : (4:ℕ)≠0)] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have ht := hg.mul (hr.add (origin_singular_log_weight_limit.const_mul (4*originSingularCoefficient L ν 4)))
  simp only [mul_zero,add_zero,mul_one] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (origin_singular_scaled_identity L ν z (Complex.slitPlane_ne_zero hz)).symm

end RWZ
