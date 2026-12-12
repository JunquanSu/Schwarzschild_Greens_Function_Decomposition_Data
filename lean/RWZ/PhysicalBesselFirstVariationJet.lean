import RWZ.PhysicalBesselFirstVariationSecond

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def physicalOriginRootFactor (ρ : ℂ) : ℂ :=
  Complex.exp (Complex.log (2*physicalOriginFactor ρ)/2)

theorem physical_bessel_root_factor_analytic : AnalyticAt ℂ physicalOriginRootFactor 0 := by
  have hs : 2*physicalOriginFactor 0 ∈ Complex.slitPlane := by
    norm_num [physical_origin_factor_zero,Complex.slitPlane]
  exact (((analyticAt_const.mul physical_origin_factor_analytic_zero).clog hs).div
    analyticAt_const (by norm_num : (2:ℂ) ≠ 0)).cexp'

theorem physical_bessel_root_factor_zero : physicalOriginRootFactor 0 = 1 := by
  simp [physicalOriginRootFactor,physical_origin_factor_zero]

theorem physical_bessel_root_factor_first : HasDerivAt physicalOriginRootFactor (1/3:ℂ) 0 := by
  have hg : HasDerivAt physicalOriginFactor (1/3:ℂ) 0 := by
    simpa only [physical_bessel_factor_first_derivative] using
      physical_origin_factor_analytic_zero.differentiableAt.hasDerivAt
  have hs : 2*physicalOriginFactor 0 ∈ Complex.slitPlane := by
    norm_num [physical_origin_factor_zero,Complex.slitPlane]
  simpa [physical_origin_factor_zero] using (((hg.const_mul 2).clog hs).div_const 2).cexp

theorem physical_bessel_uniformizer_second : deriv (deriv physicalOriginUniformizer) 0 = (2/3:ℂ) := by
  have heq : deriv physicalOriginUniformizer =ᶠ[𝓝 0]
      (fun ρ : ℂ => physicalOriginRootFactor ρ+ρ*deriv physicalOriginRootFactor ρ) := by
    filter_upwards [physical_bessel_root_factor_analytic.eventually_analyticAt] with ρ ha
    have hd := (hasDerivAt_id ρ).mul ha.differentiableAt.hasDerivAt
    have h : HasDerivAt physicalOriginUniformizer
        (physicalOriginRootFactor ρ+ρ*deriv physicalOriginRootFactor ρ) ρ := by
      convert hd using 1
      dsimp
      ring
    exact h.deriv
  have hd : HasDerivAt (fun ρ : ℂ => physicalOriginRootFactor ρ+ρ*deriv physicalOriginRootFactor ρ)
      (2/3:ℂ) 0 := by
    convert physical_bessel_root_factor_first.add
      ((hasDerivAt_id (0:ℂ)).mul physical_bessel_root_factor_analytic.deriv.differentiableAt.hasDerivAt) using 1
    rw [physical_bessel_root_factor_first.deriv]
    norm_num
  rw [heq.deriv_eq,hd.deriv]

theorem physical_bessel_inverse_second : deriv (deriv physicalOriginInverse) 0 = (-2/3:ℂ) := by
  have heq : (fun w : ℂ => deriv physicalOriginUniformizer (physicalOriginInverse w)*
      deriv physicalOriginInverse w) =ᶠ[𝓝 0] (fun _ => (1:ℂ)) := by
    have hc : Tendsto physicalOriginInverse (𝓝 0) (𝓝 0) := by
      simpa only [physical_origin_inverse_zero] using physical_origin_inverse_derivative_zero.continuousAt.tendsto
    have hU := hc.eventually physical_origin_uniformizer_analytic_zero.eventually_analyticAt
    have hloc : (fun w : ℂ => physicalOriginUniformizer (physicalOriginInverse w)) =ᶠ[𝓝 0] (fun w => w) :=
      physical_origin_inverse_right
    filter_upwards [hU,physical_origin_inverse_analytic_zero.eventually_analyticAt,hloc.deriv]
      with w hUw hIw he
    have hd := hUw.differentiableAt.hasDerivAt.comp w hIw.differentiableAt.hasDerivAt
    change HasDerivAt (fun z : ℂ => physicalOriginUniformizer (physicalOriginInverse z)) _ w at hd
    rw [hd.deriv] at he
    simpa only [deriv_id''] using he
  have hU : HasDerivAt (deriv physicalOriginUniformizer) (2/3:ℂ) (physicalOriginInverse 0) := by
    rw [physical_origin_inverse_zero]
    simpa only [physical_bessel_uniformizer_second] using
      physical_origin_uniformizer_analytic_zero.deriv.differentiableAt.hasDerivAt
  have hd := (hU.comp (0:ℂ) physical_origin_inverse_derivative_zero).mul
    physical_origin_inverse_analytic_zero.deriv.differentiableAt.hasDerivAt
  change HasDerivAt (fun w : ℂ => deriv physicalOriginUniformizer (physicalOriginInverse w)*
    deriv physicalOriginInverse w) _ 0 at hd
  have he := heq.deriv_eq
  rw [hd.deriv] at he
  norm_num only [physical_origin_inverse_zero,physical_origin_uniformizer_derivative_zero.deriv,
    physical_origin_inverse_derivative_zero.deriv,deriv_const',mul_one,one_mul,Function.comp_apply] at he
  linear_combination he

theorem physical_bessel_cleared_radial_second (L : ℝ) :
    deriv (deriv (physicalBesselClearedRadial L)) 0 = (2/3:ℂ)*(1-(L:ℂ)) := by
  let u : ℂ → ℂ := fun ρ => (ρ-1)*((L:ℂ)*ρ-3)
  let u1 : ℂ → ℂ := fun ρ => 2*(L:ℂ)*ρ-((L:ℂ)+3)
  have hu (ρ : ℂ) : HasDerivAt u (u1 ρ) ρ := by
    convert ((hasDerivAt_id ρ).sub_const 1).mul (((hasDerivAt_id ρ).const_mul (L:ℂ)).sub_const 3) using 1
    dsimp [u1]
    ring
  have hu1 : HasDerivAt u1 (2*(L:ℂ)) 0 := by
    simpa only [u1,id_eq,mul_one] using
      ((hasDerivAt_id (0:ℂ)).const_mul (2*(L:ℂ))).sub_const ((L:ℂ)+3)
  have heq : deriv (physicalBesselClearedRadial L) =ᶠ[𝓝 0]
      (fun ρ : ℂ => 8*physicalOriginFactor ρ*deriv physicalOriginFactor ρ*u ρ+
        4*(physicalOriginFactor ρ)^2*u1 ρ) := by
    filter_upwards [physical_origin_factor_analytic_zero.eventually_analyticAt] with ρ ha
    have hd := ((ha.differentiableAt.hasDerivAt.pow 2).const_mul 4).mul (hu ρ)
    have h : HasDerivAt (physicalBesselClearedRadial L)
        (8*physicalOriginFactor ρ*deriv physicalOriginFactor ρ*u ρ+
          4*(physicalOriginFactor ρ)^2*u1 ρ) ρ := by
      convert hd using 1
      dsimp
      ring
    exact h.deriv
  have hg := physical_origin_factor_analytic_zero.differentiableAt.hasDerivAt
  have hg1 := physical_origin_factor_analytic_zero.deriv.differentiableAt.hasDerivAt
  have hd := ((((hg.const_mul 8).mul hg1).mul (hu 0)).add
    (((hg.pow 2).const_mul 4).mul hu1))
  rw [heq.deriv_eq,hd.deriv]
  norm_num [u,u1,physical_origin_factor_zero,physical_bessel_factor_first_derivative,
    physical_bessel_factor_second_derivative]
  ring

end RWZ
