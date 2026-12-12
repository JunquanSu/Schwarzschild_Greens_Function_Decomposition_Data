import RWZ.PhysicalBesselFirstVariationLaurent

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem physical_bessel_factor_euler_derivative : ∀ᶠ ρ : ℂ in 𝓝 0,
    3*deriv physicalOriginFactor ρ+ρ*deriv (deriv physicalOriginFactor) ρ = 1/(1-ρ)^2 := by
  have heq : (fun ρ : ℂ => 2*physicalOriginFactor ρ+ρ*deriv physicalOriginFactor ρ) =ᶠ[𝓝 0]
      (fun ρ => 1/(1-ρ)) := physical_bessel_factor_euler
  filter_upwards [physical_origin_factor_analytic_zero.eventually_analyticAt,heq.deriv,
    eventually_ne_nhds (by norm_num : (0:ℂ) ≠ 1)] with ρ ha he hρ
  have hn : 1-ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ)
  have hL : HasDerivAt (fun z : ℂ => 2*physicalOriginFactor z+z*deriv physicalOriginFactor z)
      (3*deriv physicalOriginFactor ρ+ρ*deriv (deriv physicalOriginFactor) ρ) ρ := by
    convert (ha.differentiableAt.hasDerivAt.const_mul 2).add
      ((hasDerivAt_id ρ).mul ha.deriv.differentiableAt.hasDerivAt) using 1
    dsimp
    ring
  have hR : HasDerivAt (fun z : ℂ => 1/(1-z)) (1/(1-ρ)^2) ρ := by
    convert (((hasDerivAt_const ρ (1:ℂ)).sub (hasDerivAt_id ρ)).inv hn) using 1 <;>
      simp [id,one_div]
  rw [hL.deriv,hR.deriv] at he
  exact he

theorem physical_bessel_factor_second_derivative : deriv (deriv physicalOriginFactor) 0 = (1/2:ℂ) := by
  have ha := physical_origin_factor_analytic_zero
  have hL : HasDerivAt (fun ρ : ℂ => 3*deriv physicalOriginFactor ρ+ρ*deriv (deriv physicalOriginFactor) ρ)
      (4*deriv (deriv physicalOriginFactor) 0) 0 := by
    convert (ha.deriv.differentiableAt.hasDerivAt.const_mul 3).add
      ((hasDerivAt_id (0:ℂ)).mul ha.deriv.deriv.differentiableAt.hasDerivAt) using 1
    dsimp
    ring
  have hR : HasDerivAt (fun ρ : ℂ => 1/(1-ρ)^2) 2 0 := by
    convert ((((hasDerivAt_const (0:ℂ) (1:ℂ)).sub (hasDerivAt_id (0:ℂ))).pow 2).inv (by norm_num)) using 1 <;>
      norm_num [id,one_div]
  have heq : (fun ρ : ℂ => 3*deriv physicalOriginFactor ρ+ρ*deriv (deriv physicalOriginFactor) ρ) =ᶠ[𝓝 0]
      (fun ρ => 1/(1-ρ)^2) := physical_bessel_factor_euler_derivative
  have he := heq.deriv_eq
  rw [hL.deriv,hR.deriv] at he
  linear_combination (1/4:ℂ)*he

end RWZ
