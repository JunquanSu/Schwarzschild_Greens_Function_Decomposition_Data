import RWZ.PhysicalBesselPotentialBranch

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem physical_origin_factor_identity (ρ : ℂ) :
    ρ^2*physicalOriginFactor ρ = -physicalOriginPhase ρ := by
  by_cases he : ρ=0
  · simp [he,physical_origin_phase_zero]
  · simp only [physicalOriginFactor,if_neg he,physicalOriginQuadratic]
    field_simp
    ring

theorem physical_origin_factor_ne_zero (ρ : ℂ) (hρ : ‖ρ‖ ≤ 1/8) :
    physicalOriginFactor ρ ≠ 0 := by
  have he := physical_origin_factor_error ρ hρ
  intro hz
  rw [hz] at he
  norm_num at he
  linarith

theorem physical_origin_uniformizer_square (ρ : ℂ) (hρ : ‖ρ‖ ≤ 1/8) :
    (physicalOriginUniformizer ρ)^2 = -2*physicalOriginPhase ρ := by
  have hn : 2*physicalOriginFactor ρ ≠ 0 :=
    mul_ne_zero (by norm_num) (physical_origin_factor_ne_zero ρ hρ)
  have he : (Complex.exp (Complex.log (2*physicalOriginFactor ρ)/2))^2 =
      2*physicalOriginFactor ρ := by
    rw [pow_two,←Complex.exp_add]
    convert Complex.exp_log hn using 1
    congr 1
    ring
  unfold physicalOriginUniformizer
  rw [mul_pow,he]
  calc
    _ = 2*(ρ^2*physicalOriginFactor ρ) := by ring
    _ = _ := by rw [physical_origin_factor_identity]; ring

/-- A constructed holomorphic inverse germ, with branch fixed by derivative one. -/
noncomputable def physicalOriginInverse : ℂ → ℂ :=
  physical_origin_uniformizer_strict_derivative_zero.localInverse
    physicalOriginUniformizer 1 0 (by norm_num)

theorem physical_origin_inverse_right :
    ∀ᶠ w : ℂ in 𝓝 0, physicalOriginUniformizer (physicalOriginInverse w) = w := by
  have hf := physical_origin_uniformizer_strict_derivative_zero.hasStrictFDerivAt_equiv
    (by norm_num : (1:ℂ) ≠ 0)
  simpa only [physical_origin_uniformizer_zero] using hf.eventually_right_inverse

theorem physical_origin_inverse_left :
    ∀ᶠ ρ : ℂ in 𝓝 0, physicalOriginInverse (physicalOriginUniformizer ρ) = ρ := by
  have hf := physical_origin_uniformizer_strict_derivative_zero.hasStrictFDerivAt_equiv
    (by norm_num : (1:ℂ) ≠ 0)
  exact hf.eventually_left_inverse

theorem physical_origin_inverse_zero : physicalOriginInverse 0 = 0 := by
  have h := physical_origin_inverse_left.self_of_nhds
  simpa only [physical_origin_uniformizer_zero] using h

theorem physical_origin_inverse_derivative_zero : HasDerivAt physicalOriginInverse 1 0 := by
  have h := physical_origin_uniformizer_strict_derivative_zero.to_localInverse
    (by norm_num : (1:ℂ) ≠ 0)
  simpa only [physical_origin_uniformizer_zero,inv_one] using h.hasDerivAt

theorem physical_origin_inverse_analytic_zero : AnalyticAt ℂ physicalOriginInverse 0 := by
  let hf := physical_origin_uniformizer_strict_derivative_zero.hasStrictFDerivAt_equiv
    (by norm_num : (1:ℂ) ≠ 0)
  have ha := (hf.toPartialHomeomorph physicalOriginUniformizer).analyticAt_symm'
    hf.mem_toPartialHomeomorph_source physical_origin_uniformizer_analytic_zero hf.hasFDerivAt.fderiv
  simpa only [HasStrictFDerivAt.toPartialHomeomorph_coe,physical_origin_uniformizer_zero] using ha

theorem physical_origin_inverse_phase :
    ∀ᶠ w : ℂ in 𝓝 0, physicalOriginPhase (physicalOriginInverse w) = -w^2/2 := by
  have hc : Tendsto physicalOriginInverse (𝓝 0) (𝓝 0) := by
    simpa only [physical_origin_inverse_zero] using physical_origin_inverse_derivative_zero.continuousAt.tendsto
  have hb : ∀ᶠ w : ℂ in 𝓝 0, ‖physicalOriginInverse w‖ < 1/8 :=
    (continuous_norm.continuousAt.tendsto.comp hc).eventually
      (eventually_lt_nhds (by norm_num : ‖(0:ℂ)‖ < 1/8))
  filter_upwards [physical_origin_inverse_right,hb] with w hw hwb
  have hs := physical_origin_uniformizer_square (physicalOriginInverse w) hwb.le
  rw [hw] at hs
  linear_combination (1/2:ℂ)*hs

end RWZ
