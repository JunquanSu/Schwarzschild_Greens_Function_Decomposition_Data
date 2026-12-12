import RWZ.PhysicalBesselPotentialScaled
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

/-- The removable quadratic phase factor, with its independently proved value at zero. -/
noncomputable def physicalOriginFactor (ρ : ℂ) : ℂ :=
  if ρ=0 then 1/2 else physicalOriginQuadratic ρ

theorem physical_origin_factor_zero : physicalOriginFactor 0 = (1/2:ℂ) := by
  simp [physicalOriginFactor]

theorem physical_origin_factor_error (ρ : ℂ) (hρ : ‖ρ‖ ≤ 1/8) :
    ‖physicalOriginFactor ρ-(1/2:ℂ)‖ ≤ ‖ρ‖ := by
  by_cases he : ρ=0
  · simp [he,physical_origin_factor_zero]
  · simpa [physicalOriginFactor,he] using physical_origin_quadratic_error ρ hρ he

theorem physical_origin_factor_continuous_zero : ContinuousAt physicalOriginFactor 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min ε (1/8),lt_min hε (by norm_num),?_⟩
  intro ρ hρ
  rw [dist_zero_right] at hρ
  rw [dist_eq_norm,physical_origin_factor_zero]
  exact (physical_origin_factor_error ρ (le_of_lt (hρ.trans_le (min_le_right _ _)))).trans_lt
    (hρ.trans_le (min_le_left _ _))

theorem physical_origin_phase_analytic (ρ : ℂ) (hρ : ‖ρ‖ < 1) :
    AnalyticAt ℂ physicalOriginPhase ρ := by
  have hs : 1-ρ ∈ Complex.slitPlane := by
    simpa only [sub_eq_add_neg] using
      Complex.mem_slitPlane_of_norm_lt_one (show ‖-ρ‖ < 1 by simpa)
  exact analyticAt_id.add ((analyticAt_const.sub analyticAt_id).clog hs)

theorem physical_origin_factor_analytic_nonzero (ρ : ℂ) (hρ : ‖ρ‖ < 1) (hρ0 : ρ ≠ 0) :
    AnalyticAt ℂ physicalOriginFactor ρ := by
  have ha : AnalyticAt ℂ physicalOriginQuadratic ρ :=
    ((physical_origin_phase_analytic ρ hρ).neg).div (analyticAt_id.pow 2) (pow_ne_zero _ hρ0)
  apply ha.congr
  filter_upwards [eventually_ne_nhds hρ0] with z hz
  simp [physicalOriginFactor,hz]

theorem physical_origin_factor_analytic_zero : AnalyticAt ℂ physicalOriginFactor 0 := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _
    physical_origin_factor_continuous_zero
  have hb : ∀ᶠ ρ : ℂ in 𝓝 (0:ℂ), ‖ρ‖ < 1 := by
    exact continuous_norm.continuousAt.tendsto.eventually
      (eventually_lt_nhds (by norm_num : ‖(0:ℂ)‖ < 1))
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ρ hρ hρ0
  exact (physical_origin_factor_analytic_nonzero ρ hρ (by simpa using hρ0)).differentiableAt

/-- Uniformizing coordinate with the branch fixed by w'(0)=1. -/
noncomputable def physicalOriginUniformizer (ρ : ℂ) : ℂ :=
  ρ*Complex.exp (Complex.log (2*physicalOriginFactor ρ)/2)

theorem physical_origin_uniformizer_zero : physicalOriginUniformizer 0 = 0 := by
  simp [physicalOriginUniformizer]

theorem physical_origin_uniformizer_analytic_zero : AnalyticAt ℂ physicalOriginUniformizer 0 := by
  have hs : 2*physicalOriginFactor 0 ∈ Complex.slitPlane := by
    norm_num [physical_origin_factor_zero,Complex.slitPlane]
  exact analyticAt_id.mul ((((analyticAt_const.mul physical_origin_factor_analytic_zero).clog hs).div
    analyticAt_const (by norm_num : (2:ℂ) ≠ 0))).cexp'

theorem physical_origin_uniformizer_derivative_zero :
    HasDerivAt physicalOriginUniformizer 1 0 := by
  have hf := physical_origin_factor_analytic_zero.differentiableAt.hasDerivAt
  have hs : 2*physicalOriginFactor 0 ∈ Complex.slitPlane := by
    norm_num [physical_origin_factor_zero,Complex.slitPlane]
  have h := (hasDerivAt_id (0:ℂ)).mul ((((hf.const_mul 2).clog hs).div_const 2).cexp)
  simpa [physical_origin_factor_zero] using h

theorem physical_origin_uniformizer_strict_derivative_zero :
    HasStrictDerivAt physicalOriginUniformizer 1 0 := by
  obtain ⟨p,hp⟩ := physical_origin_uniformizer_analytic_zero
  have he := hp.hasDerivAt.unique physical_origin_uniformizer_derivative_zero
  rw [←he]
  exact hp.hasStrictDerivAt

end RWZ
