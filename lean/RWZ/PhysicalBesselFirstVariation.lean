import RWZ.PhysicalBesselPotentialInverse

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem physical_bessel_factor_euler : ∀ᶠ ρ : ℂ in 𝓝 0,
    2*physicalOriginFactor ρ+ρ*deriv physicalOriginFactor ρ = 1/(1-ρ) := by
  have hb : ∀ᶠ ρ : ℂ in 𝓝 0, ‖ρ‖ < 1 :=
    continuous_norm.continuousAt.tendsto.eventually
      (eventually_lt_nhds (by norm_num : ‖(0:ℂ)‖ < 1))
  filter_upwards [physical_origin_factor_analytic_zero.eventually_analyticAt,hb] with ρ ha hρ
  by_cases hρ0 : ρ=0
  · subst ρ
    norm_num [physical_origin_factor_zero]
  · have hn : 1-ρ ≠ 0 := by
      intro he
      have h : ρ=1 := by linear_combination -he
      simp [h] at hρ
    have hn' : ρ-1 ≠ 0 := by
      intro he
      apply hn
      linear_combination -he
    have hd := (hasDerivAt_pow 2 ρ).mul ha.differentiableAt.hasDerivAt
    have heq : (fun z : ℂ => z^2*physicalOriginFactor z) = fun z => -physicalOriginPhase z :=
      funext physical_origin_factor_identity
    rw [heq] at hd
    have he := hd.unique (physical_origin_phase_derivative ρ hρ).neg
    apply mul_left_cancel₀ hρ0
    calc
      ρ*(2*physicalOriginFactor ρ+ρ*deriv physicalOriginFactor ρ) =
          (2:ℂ)*ρ*physicalOriginFactor ρ+ρ^2*deriv physicalOriginFactor ρ := by ring
      _ = -(ρ/(ρ-1)) := by convert he using 1; norm_num
      _ = ρ*(1/(1-ρ)) := by field_simp [hn,hn']; ring

theorem physical_bessel_factor_first_derivative : deriv physicalOriginFactor 0 = (1/3:ℂ) := by
  have ha := physical_origin_factor_analytic_zero
  have hL : HasDerivAt (fun ρ : ℂ => 2*physicalOriginFactor ρ+ρ*deriv physicalOriginFactor ρ)
      (3*deriv physicalOriginFactor 0) 0 := by
    convert (ha.differentiableAt.hasDerivAt.const_mul 2).add
      ((hasDerivAt_id (0:ℂ)).mul ha.deriv.differentiableAt.hasDerivAt) using 1
    dsimp
    ring
  have hR : HasDerivAt (fun ρ : ℂ => 1/(1-ρ)) 1 0 := by
    convert (((hasDerivAt_const (0:ℂ) (1:ℂ)).sub (hasDerivAt_id (0:ℂ))).inv (by norm_num)) using 1 <;>
      norm_num [id,one_div]
  have heq : (fun ρ : ℂ => 2*physicalOriginFactor ρ+ρ*deriv physicalOriginFactor ρ) =ᶠ[𝓝 0]
      (fun ρ => 1/(1-ρ)) := physical_bessel_factor_euler
  have he := heq.deriv_eq
  rw [hL.deriv,hR.deriv] at he
  linear_combination (1/3:ℂ)*he

end RWZ
