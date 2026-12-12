import RWZ.HorizonLowerPropagationFront
import RWZ.HorizonSplitResidueControls

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

theorem horizon_lower_free_exponential_energy (s : ℂ) (X : ℝ) :
    horizonLowerEnergy (Complex.exp (s*(X:ℂ))) (Complex.exp (s*(X:ℂ))) =
      2*Real.exp (2*s.re*X) := by
  have h := horizon_lower_energy_exponential_scale s X 1 1
  norm_num [horizonLowerEnergy,Complex.normSq_apply] at h ⊢
  simpa only [mul_comm] using h

theorem horizon_lower_free_canonical_energy {s : ℂ} (hs : s ≠ 0) (X : ℝ) :
    horizonLowerEnergy (canonicalHorizon horizonSplitFreeExpansion s X)
      (deriv (canonicalHorizon horizonSplitFreeExpansion s) X/s) = 2*Real.exp (2*s.re*X) := by
  have hf : canonicalHorizon horizonSplitFreeExpansion s = fun t : ℝ => Complex.exp (s*(t:ℂ)) :=
    funext (horizon_split_free_horizon s)
  rw [hf,(complex_horizon_exp_derivative s X).deriv,mul_div_cancel_right₀ _ hs]
  exact horizon_lower_free_exponential_energy s X

theorem horizon_lower_free_imaginary_energy (X : ℝ) :
    horizonLowerEnergy (canonicalHorizon horizonSplitFreeExpansion Complex.I X)
      (deriv (canonicalHorizon horizonSplitFreeExpansion Complex.I) X/Complex.I) = 2 := by
  rw [horizon_lower_free_canonical_energy Complex.I_ne_zero]
  norm_num

theorem horizon_lower_wrong_free_growth_rejected :
    ¬horizonLowerEnergy (canonicalHorizon horizonSplitFreeExpansion 1 1)
      (deriv (canonicalHorizon horizonSplitFreeExpansion 1) 1/1) ≤ 2 := by
  rw [horizon_lower_free_canonical_energy (by norm_num)]
  norm_num

theorem horizon_lower_actual_rw_front_known :
    Tendsto (fun n : ℕ => ∫ θ in (0:ℝ)..π,
      horizonLowerDirectDensity (physicalRWExpansion 6) n 0 (-1) (-1) θ) atTop (𝓝 (-π/2:ℂ)) :=
  horizon_lower_diagonal_front_limit (physicalRWExpansion 6) (physicalComplexRW 6)
    (physical_complex_rw_analytic 6) rfl (physical_rw_integrable (by norm_num)) (-1) (by norm_num)

theorem horizon_lower_actual_zerilli_front_known :
    Tendsto (fun n : ℕ => ∫ θ in (0:ℝ)..π,
      horizonLowerDirectDensity (physicalZerilliExpansion 2 (by norm_num)) n 0 (-1) (-1) θ)
      atTop (𝓝 (-π/2:ℂ)) :=
  horizon_lower_diagonal_front_limit (physicalZerilliExpansion 2 (by norm_num)) (physicalComplexZerilli 2)
    (physical_complex_zerilli_analytic (by norm_num)) rfl
    (physical_zerilli_integrable (by norm_num)) (-1) (by norm_num)

theorem horizon_lower_actual_rw_front_not_zero :
    ¬Tendsto (fun n : ℕ => ∫ θ in (0:ℝ)..π,
      horizonLowerDirectDensity (physicalRWExpansion 6) n 0 (-1) (-1) θ) atTop (𝓝 0) := by
  intro h
  have he := tendsto_nhds_unique horizon_lower_actual_rw_front_known h
  have hr := congrArg Complex.re he
  norm_num at hr
  linarith [Real.pi_pos]

theorem horizon_lower_actual_rw_wrong_orientation_rejected :
    ¬Tendsto (fun n : ℕ => ∫ θ in (0:ℝ)..π,
      horizonLowerDirectDensity (physicalRWExpansion 6) n 0 (-1) (-1) θ) atTop (𝓝 (π/2:ℂ)) := by
  intro h
  have he := tendsto_nhds_unique horizon_lower_actual_rw_front_known h
  have hr := congrArg Complex.re he
  norm_num at hr
  linarith [Real.pi_pos]

end RWZ
