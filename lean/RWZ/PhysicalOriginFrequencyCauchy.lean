import RWZ.PhysicalOriginFrequencyCoefficients

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def physicalOriginFrequencyRadius (L : ℝ) (ν0 : ℂ) (A : ℝ) : ℝ :=
  (8*physicalOriginFrequencyScale L ν0 A)⁻¹

theorem physical_origin_frequency_radius_pos (L : ℝ) (ν0 : ℂ) (A : ℝ) :
    0 < physicalOriginFrequencyRadius L ν0 A := by
  have hM := physical_origin_frequency_scale_ge_one L ν0 A
  unfold physicalOriginFrequencyRadius
  positivity

theorem physical_origin_frequency_radius_small (L : ℝ) (ν0 ρ : ℂ) (A : ℝ)
    (hρ : ‖ρ‖ ≤ physicalOriginFrequencyRadius L ν0 A) :
    physicalOriginFrequencyScale L ν0 A*‖ρ‖ < 1/4 := by
  have hM : 0 < physicalOriginFrequencyScale L ν0 A := by
    linarith [physical_origin_frequency_scale_ge_one L ν0 A]
  have hh := mul_le_mul_of_nonneg_left hρ hM.le
  have he : physicalOriginFrequencyScale L ν0 A*physicalOriginFrequencyRadius L ν0 A = 1/8 := by
    unfold physicalOriginFrequencyRadius
    field_simp [hM.ne']
    ring
  rw [he] at hh
  linarith

/-- A common spatial Cauchy circle proves a uniform actual coefficient
bound on the whole enlarged frequency disk, with no coefficient premise. -/
theorem physical_origin_frequency_singular_coefficient_bound (L : ℝ) (ν0 ζ : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1)) (n : ℕ) :
    ‖originSingularCoefficient L ζ n‖ ≤ 8*(physicalOriginFrequencyRadius L ν0 A)⁻¹^n := by
  let r := physicalOriginFrequencyRadius L ν0 A
  have hr : 0 < r := physical_origin_frequency_radius_pos L ν0 A
  let f := originSingularFactor L ζ
  have hsp (ρ : ℂ) (hρ : ρ ∈ closedBall (0:ℂ) r) : AnalyticAt ℂ f ρ := by
    apply physical_origin_frequency_factor_spatial L ν0 ζ ρ A hA hζ
    exact physical_origin_frequency_radius_small L ν0 ρ A (mem_closedBall_zero_iff.mp hρ)
  have hbd (ρ : ℂ) (hρ : ρ ∈ closedBall (0:ℂ) r) : ‖f ρ‖ ≤ 8 := by
    apply physical_origin_frequency_factor_bound L ν0 ζ ρ A hA hζ
    exact physical_origin_frequency_radius_small L ν0 ρ A (mem_closedBall_zero_iff.mp hρ)
  have hd : DifferentiableOn ℂ f (closedBall (0:ℂ) r) :=
    fun ρ hρ => (hsp ρ hρ).differentiableAt.differentiableWithinAt
  let R : NNReal := ⟨r,hr.le⟩
  have hC := hd.hasFPowerSeriesOnBall (R:=R) hr
  have hq := (origin_singular_actual_series L ζ).eq_formalMultilinearSeries hC.hasFPowerSeriesAt
  have hnorm : ‖originSingularCoefficient L ζ n‖ = ‖cauchyPowerSeries f 0 r n‖ := by
    simpa only [FormalMultilinearSeries.ofScalars_norm] using
      congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => ‖p n‖) hq
  have hcir (θ : ℝ) : circleMap (0:ℂ) r θ ∈ closedBall (0:ℂ) r :=
    sphere_subset_closedBall (circleMap_mem_sphere (0:ℂ) hr.le θ)
  have hc : Continuous (fun θ : ℝ => f (circleMap (0:ℂ) r θ)) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    exact (hsp _ (hcir θ)).continuousAt.comp (continuous_circleMap (0:ℂ) r).continuousAt
  have hi : (∫ θ : ℝ in (0)..2*π, ‖f (circleMap (0:ℂ) r θ)‖) ≤
      (∫ _θ : ℝ in (0)..2*π, (8:ℝ)) := intervalIntegral.integral_mono_on Real.two_pi_pos.le
    (hc.norm.intervalIntegrable 0 (2*π)) (continuous_const.intervalIntegrable 0 (2*π))
    (fun θ _ => hbd _ (hcir θ))
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hi
  have havg : (2*π)⁻¹*(∫ θ : ℝ in (0)..2*π, ‖f (circleMap (0:ℂ) r θ)‖) ≤ 8 := by
    calc
      _ ≤ (2*π)⁻¹*((2*π)*8) := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = 8 := by rw [inv_mul_cancel_left₀ Real.two_pi_pos.ne']
  rw [hnorm]
  calc
    _ ≤ ((2*π)⁻¹*(∫ θ : ℝ in (0)..2*π, ‖f (circleMap (0:ℂ) r θ)‖))*|r|⁻¹^n :=
      norm_cauchyPowerSeries_le f 0 r n
    _ ≤ 8*r⁻¹^n := by
      rw [abs_of_pos hr]
      exact mul_le_mul_of_nonneg_right havg (by positivity)

theorem physical_origin_frequency_primitive_coefficient_bound (L : ℝ) (ν0 ζ : ℂ) (A : ℝ)
    (hA : 0 ≤ A) (hζ : ζ ∈ closedBall ν0 (A+1)) (n : ℕ) :
    ‖originSingularPrimitiveCoeff L ζ n‖ ≤
      8*(physicalOriginFrequencyRadius L ν0 A)⁻¹^(n+5) := by
  rw [physical_origin_frequency_primitive_coefficient]
  exact physical_origin_frequency_singular_coefficient_bound L ν0 ζ A hA hζ (n+5)

end RWZ
