import RWZ.ExteriorInverseGlobal
import RWZ.ExteriorInverseIntegral

namespace RWZ
open Real Complex Set Metric Filter
open scoped Topology

def exteriorRightHalfPlane : Set ℂ := {X | 0 < X.re}

theorem exterior_right_halfplane_open : IsOpen exteriorRightHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

theorem exterior_tortoise_strict_derivative (ρ : ℂ) (hs : ρ-1 ∈ Complex.slitPlane) :
    HasStrictDerivAt exteriorComplexTortoise (1+(ρ-1)⁻¹) ρ := by
  have hl := (Complex.hasStrictDerivAt_log hs).comp ρ ((hasStrictDerivAt_id ρ).sub_const 1)
  simpa only [exteriorComplexTortoise,mul_one] using (hasStrictDerivAt_id ρ).add hl

theorem exterior_slit_rho_ne_zero {ρ : ℂ} (hs : ρ-1 ∈ Complex.slitPlane) : ρ ≠ 0 := by
  intro he
  rw [he] at hs
  norm_num [Complex.mem_slitPlane_iff] at hs

/-- Whole-halfplane holomorphy comes from a proved unique inverse and the
local inverse function theorem. No monodromy/existence conclusion is
postulated. The local left-inverse is obtained from actual uniqueness. -/
theorem exterior_complex_derivative (X : ℂ) (hX : 0 < X.re) :
    HasDerivAt exteriorComplexRho ((exteriorComplexRho X-1)/exteriorComplexRho X) X := by
  let ρ := exteriorComplexRho X
  have hi := exterior_complex_inverse X hX
  have hρ := exterior_slit_rho_ne_zero hi.1
  have hρ1 := Complex.slitPlane_ne_zero hi.1
  have hf := exterior_tortoise_strict_derivative ρ hi.1
  have hd : 1+(ρ-1)⁻¹ = ρ/(ρ-1) := by field_simp [show ρ-1 ≠ 0 from hρ1]
  have hdn : 1+(ρ-1)⁻¹ ≠ 0 := by rw [hd]; exact div_ne_zero hρ hρ1
  have hs : ∀ᶠ u in 𝓝 ρ, u-1 ∈ Complex.slitPlane :=
    (Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const)).mem_nhds hi.1
  have hreal : 0 < (exteriorComplexTortoise ρ).re := by rw [hi.2]; exact hX
  have hr : ∀ᶠ u in 𝓝 ρ, 0 < (exteriorComplexTortoise u).re :=
    (Complex.continuous_re.continuousAt.comp hf.continuousAt).tendsto.eventually
      (eventually_gt_nhds hreal)
  have hleft : ∀ᶠ u in 𝓝 ρ, exteriorComplexRho (exteriorComplexTortoise u) = u := by
    filter_upwards [hs,hr] with u hsu hru
    exact (exterior_complex_unique (exteriorComplexTortoise u) u hru hsu rfl).symm
  have hh := (hf.to_local_left_inverse hdn hleft).hasDerivAt
  rw [hi.2] at hh
  simpa only [hd,inv_div] using hh

theorem exterior_complex_analytic : AnalyticOnNhd ℂ exteriorComplexRho exteriorRightHalfPlane := by
  apply DifferentiableOn.analyticOnNhd _ exterior_right_halfplane_open
  intro X hX
  exact (exterior_complex_derivative X hX).differentiableAt.differentiableWithinAt

/-- Exact gluing by uniqueness on the specified radial Log sheet. -/
theorem exterior_far_global_agree (X : ℂ) (hX : 0 < X.re) (hfar : X ∈ exteriorFarDomain) :
    exteriorFarRho X = exteriorComplexRho X := by
  have hi := exterior_far_inverse X hfar
  exact exterior_complex_unique X (exteriorFarRho X) hX hi.2.2.1 hi.1

def exteriorAnalyticDomain : Set ℂ := exteriorRightHalfPlane ∪ exteriorFarDomain

noncomputable def exteriorAnalyticRho (X : ℂ) : ℂ :=
  if 0 < X.re then exteriorComplexRho X else exteriorFarRho X

theorem exterior_analytic_rho_right (X : ℂ) (hX : 0 < X.re) :
    exteriorAnalyticRho X = exteriorComplexRho X := by simp only [exteriorAnalyticRho,if_pos hX]

theorem exterior_analytic_rho_far (X : ℂ) (hX : X ∈ exteriorFarDomain) :
    exteriorAnalyticRho X = exteriorFarRho X := by
  by_cases hr : 0 < X.re
  · rw [exteriorAnalyticRho,if_pos hr,exterior_far_global_agree X hr hX]
  · rw [exteriorAnalyticRho,if_neg hr]

theorem exterior_analytic_domain_open : IsOpen exteriorAnalyticDomain :=
  exterior_right_halfplane_open.union exterior_far_domain_open

/-- The ACTUAL exterior inverse is holomorphic on Re X>0 and on the
compatible large vertical sectors extending into Re X<0. -/
theorem exterior_analytic_rho_holomorphic : AnalyticOnNhd ℂ exteriorAnalyticRho exteriorAnalyticDomain := by
  apply DifferentiableOn.analyticOnNhd _ exterior_analytic_domain_open
  intro X hX
  apply DifferentiableAt.differentiableWithinAt
  rcases hX with hr|hf
  · have he : exteriorAnalyticRho =ᶠ[𝓝 X] exteriorComplexRho := by
      filter_upwards [exterior_right_halfplane_open.mem_nhds hr] with Y hY
      exact exterior_analytic_rho_right Y hY
    exact ((exterior_complex_derivative X hr).congr_of_eventuallyEq he).differentiableAt
  · have he : exteriorAnalyticRho =ᶠ[𝓝 X] exteriorFarRho := by
      filter_upwards [exterior_far_domain_open.mem_nhds hf] with Y hY
      exact exterior_analytic_rho_far Y hY
    exact ((exterior_far_derivative X hf).congr_of_eventuallyEq he).differentiableAt

theorem exterior_analytic_inverse (X : ℂ) (hX : X ∈ exteriorAnalyticDomain) :
    exteriorAnalyticRho X-1 ∈ Complex.slitPlane ∧ exteriorComplexTortoise (exteriorAnalyticRho X) = X := by
  rcases hX with hr|hf
  · rw [exterior_analytic_rho_right X hr]
    exact exterior_complex_inverse X hr
  · rw [exterior_analytic_rho_far X hf]
    have hi := exterior_far_inverse X hf
    exact ⟨hi.2.2.1,hi.1⟩

end RWZ
