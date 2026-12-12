import RWZ.OriginSingularPrimitive

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def originSingularReduction (L : ℝ) (ν z : ℂ) : ℂ :=
  z⁻¹^4/4-originSingularCoefficient L ν 1*z⁻¹^3/3-
    originSingularCoefficient L ν 2*z⁻¹^2/2-originSingularCoefficient L ν 3*z⁻¹+
    originSingularCoefficient L ν 4*Complex.log z+originSingularAnalyticPrimitive L ν z

theorem origin_singular_reduction_derivative (L : ℝ) (ν : ℂ) :
    ∀ᶠ z : ℂ in 𝓝 0, z ∈ Complex.slitPlane →
      HasDerivAt (originSingularReduction L ν) (originSingularFactor L ν z/z^5) z := by
  obtain ⟨r,hr,hP⟩ := origin_singular_primitive_hasDerivAt L ν
  filter_upwards [ball_mem_nhds (0:ℂ) hr] with z hz
  intro hs
  have h0 := Complex.slitPlane_ne_zero hs
  have hi := (hasDerivAt_id z).inv h0
  have hh := ((((((hi.pow 4).div_const 4).sub
    (((hi.pow 3).const_mul (originSingularCoefficient L ν 1)).div_const 3)).sub
    (((hi.pow 2).const_mul (originSingularCoefficient L ν 2)).div_const 2)).sub
    (hi.const_mul (originSingularCoefficient L ν 3))).add
    ((Complex.hasDerivAt_log hs).const_mul (originSingularCoefficient L ν 4))).add
    (hP z (mem_ball_zero_iff.mp hz))
  apply hh.congr_deriv
  rw [origin_singular_factor_taylor_identity]
  dsimp only [id_eq]
  ring_nf
  field_simp [h0]
  ring

theorem origin_singular_reduction_analytic (L : ℝ) (ν : ℂ) :
    ∀ᶠ z : ℂ in 𝓝 0, z ∈ Complex.slitPlane → AnalyticAt ℂ (originSingularReduction L ν) z := by
  filter_upwards [(origin_singular_primitive_analytic L ν).eventually_analyticAt] with z hP
  intro hs
  have hi : AnalyticAt ℂ (fun w : ℂ => w⁻¹) z := analyticAt_id.inv (Complex.slitPlane_ne_zero hs)
  exact ((((((hi.pow 4).div analyticAt_const (by norm_num : (4:ℂ)≠0)).sub
    ((analyticAt_const.mul (hi.pow 3)).div analyticAt_const (by norm_num : (3:ℂ)≠0))).sub
    ((analyticAt_const.mul (hi.pow 2)).div analyticAt_const (by norm_num : (2:ℂ)≠0))).sub
    (analyticAt_const.mul hi)).add
    (analyticAt_const.mul (analyticAt_clog hs))).add hP

noncomputable def originSingularPhysical (L : ℝ) (ν z : ℂ) : ℂ :=
  4*(originRegularPhysical L ν z*originSingularReduction L ν z)

noncomputable def originSingularXState (L : ℝ) (ν z : ℂ) : ℂ :=
  (z-1)/z*deriv (originSingularPhysical L ν) z

theorem origin_singular_physical_analytic (L : ℝ) (ν : ℂ) :
    ∀ᶠ z : ℂ in 𝓝 0, z ∈ Complex.slitPlane → AnalyticAt ℂ (originSingularPhysical L ν) z := by
  filter_upwards [(origin_regular_physical_analytic L ν 0 (by simp)).eventually_analyticAt,
    origin_singular_reduction_analytic L ν] with z hF hJ
  intro hs
  exact analyticAt_const.mul (hF.mul (hJ hs))

theorem origin_singular_physical_derivative (L : ℝ) (ν : ℂ) :
    ∀ᶠ z : ℂ in 𝓝 0, z ∈ Complex.slitPlane →
      HasDerivAt (originSingularPhysical L ν)
        (4*(deriv (originRegularPhysical L ν) z*originSingularReduction L ν z+
          originRegularPhysical L ν z*(originSingularFactor L ν z/z^5))) z := by
  filter_upwards [(origin_regular_physical_analytic L ν 0 (by simp)).eventually_analyticAt,
    origin_singular_reduction_derivative L ν] with z hF hJ
  intro hs
  exact (hF.differentiableAt.hasDerivAt.mul (hJ hs)).const_mul 4

/-- Actual source-normalized ordered basis W_X[regular,singular]=4. -/
theorem origin_singular_physical_wronskian (L : ℝ) (ν : ℂ) :
    ∀ᶠ z : ℂ in 𝓝 0, z ∈ Complex.slitPlane →
      wronskian (originRegularPhysical L ν z) (originRegularXState L ν z)
        (originSingularPhysical L ν z) (originSingularXState L ν z) = 4 := by
  have hgne : ∀ᶠ z : ℂ in 𝓝 0, originRegularSum L ν z ≠ 0 := by
    have hh := (origin_regular_sum_analytic L ν 0 (by simp)).continuousAt.tendsto.eventually_ne
      (show originRegularSum L ν 0 ≠ 0 by rw [origin_regular_sum_zero]; norm_num)
    exact hh
  have hz1 : ∀ᶠ z : ℂ in 𝓝 0, z-1 ≠ 0 := by
    exact (continuous_id.sub continuous_const).tendsto 0 |>.eventually_ne (by norm_num)
  filter_upwards [origin_singular_physical_derivative L ν,hgne,hz1] with z hS hg h1
  intro hs
  have h0 := Complex.slitPlane_ne_zero hs
  have he : wronskian (originRegularPhysical L ν z) (originRegularXState L ν z)
      (originSingularPhysical L ν z) (originSingularXState L ν z) =
      4*((z-1)/z)*(originRegularPhysical L ν z)^2*(originSingularFactor L ν z/z^5) := by
    unfold wronskian originSingularXState originRegularXState
    rw [(hS hs).deriv]
    unfold originSingularPhysical
    ring
  rw [he]
  unfold originRegularPhysical originSingularFactor
  simp only [div_eq_mul_inv,one_mul,mul_inv_rev,←inv_pow]
  have hzpow : z^6*(z⁻¹)^6 = 1 := by rw [←mul_pow,mul_inv_cancel₀ h0,one_pow]
  have hgpow : (originRegularSum L ν z)^2*((originRegularSum L ν z)⁻¹)^2 = 1 := by
    rw [←mul_pow,mul_inv_cancel₀ hg,one_pow]
  calc
    _ = 4*(z^6*(z⁻¹)^6)*((z-1)*(z-1)⁻¹)*
        ((originRegularSum L ν z)^2*((originRegularSum L ν z)⁻¹)^2) := by ring
    _ = 4 := by rw [hzpow,mul_inv_cancel₀ h1,hgpow]; ring

end RWZ
