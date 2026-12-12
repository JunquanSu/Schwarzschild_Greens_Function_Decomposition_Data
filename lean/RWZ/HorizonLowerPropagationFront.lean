import RWZ.HorizonLowerPropagation

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

theorem horizon_lower_diagonal_density_identity (d : PhysicalHorizonExpansion)
    (n : ℕ) (A θ : ℝ) :
    horizonLowerDirectDensity d n 0 A A θ+(1/2:ℂ) =
      horizonLowerParameter n θ*(horizonDirectSplit d (horizonLowerParameter n θ) A A-
        freeKernel (Complex.I*horizonLowerParameter n θ) A A) := by
  have hs : horizonLowerParameter n θ ≠ 0 := norm_pos_iff.mp
    (by rw [horizon_lower_parameter_norm]; positivity)
  unfold horizonLowerDirectDensity horizonDirectSplit
  rw [GreenKernel.freeKernel_i]
  simp only [min_self,max_self,neg_neg,Complex.ofReal_zero,mul_zero,sub_self,abs_zero,neg_zero,
    Complex.exp_zero,one_mul]
  field_simp
  ring

theorem horizon_lower_diagonal_density_error (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    (hVi : Integrable d.V) (A : ℝ) (hA : A < 0) (n : ℕ)
    (hlarge : max 1 (horizonOutUniformError W A) ≤ (n:ℝ)/2+1/8)
    (hQlarge : 4*potentialMass d.V ≤ (n:ℝ)/2+1/8) (θ : ℝ) (hθ : θ ∈ Ioo 0 π) :
    ‖horizonLowerDirectDensity d n 0 A A θ+(1/2:ℂ)‖ ≤
      (4*potentialMass d.V+horizonOutUniformError W A)/((n:ℝ)/2+1/8) := by
  rw [horizon_lower_diagonal_density_identity,norm_mul,horizon_lower_parameter_norm]
  have hb := horizon_left_direct_diagonal_error d W hW hdw hVi A hA n
    (horizon_lower_parameter_norm n θ) (horizon_lower_parameter_positive n θ hθ)
    (by rwa [horizon_lower_parameter_norm]) (by rwa [horizon_lower_parameter_norm])
  rw [horizon_lower_parameter_norm] at hb
  apply (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ)≤(n:ℝ)/2+1/8)).trans_eq
  have hR : (n:ℝ)/2+1/8 ≠ 0 := ne_of_gt (by positivity)
  field_simp
  ring

theorem horizon_lower_diagonal_front_integrable (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    (hVi : Integrable d.V) (A : ℝ) (hA : A < 0) (n : ℕ)
    (hlarge : max 1 (horizonOutUniformError W A) ≤ (n:ℝ)/2+1/8)
    (hQlarge : 4*potentialMass d.V ≤ (n:ℝ)/2+1/8) :
    IntervalIntegrable (horizonLowerDirectDensity d n 0 A A) volume 0 π := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le]
  have hc : IntegrableOn (fun _ : ℝ =>
      (4*potentialMass d.V+horizonOutUniformError W A)/((n:ℝ)/2+1/8)+1/2) (Ioo 0 π) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le).mp intervalIntegrable_const
  apply hc.mono' (horizon_lower_direct_density_measurable d W hW hdw n 0 A A).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  have he := horizon_lower_diagonal_density_error d W hW hdw hVi A hA n hlarge hQlarge θ hθ
  have hn := norm_sub_norm_le (horizonLowerDirectDensity d n 0 A A θ) (-1/2:ℂ)
  norm_num [sub_neg_eq_add,norm_div] at hn
  linarith

theorem horizon_lower_diagonal_front_error (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    (hVi : Integrable d.V) (A : ℝ) (hA : A < 0) (n : ℕ)
    (hlarge : max 1 (horizonOutUniformError W A) ≤ (n:ℝ)/2+1/8)
    (hQlarge : 4*potentialMass d.V ≤ (n:ℝ)/2+1/8) :
    ‖(∫ θ in (0:ℝ)..π, horizonLowerDirectDensity d n 0 A A θ)-(-π/2:ℂ)‖ ≤
      ((4*potentialMass d.V+horizonOutUniformError W A)*π)/((n:ℝ)/2+1/8) := by
  have hi := horizon_lower_diagonal_front_integrable d W hW hdw hVi A hA n hlarge hQlarge
  have he : (∫ θ in (0:ℝ)..π, (1/2:ℂ)) = (π/2:ℂ) := by simp; ring
  have hb : ∀ᵐ θ : ℝ, θ ∈ uIoc 0 π →
      ‖horizonLowerDirectDensity d n 0 A A θ+(1/2:ℂ)‖ ≤
        (4*potentialMass d.V+horizonOutUniformError W A)/((n:ℝ)/2+1/8) := by
    have hne : ∀ᵐ θ : ℝ, θ ≠ π := by rw [ae_iff]; simp
    filter_upwards [hne] with θ hθπ
    intro ht
    rw [uIoc_of_le pi_pos.le] at ht
    exact horizon_lower_diagonal_density_error d W hW hdw hVi A hA n hlarge hQlarge θ
      ⟨ht.1,lt_of_le_of_ne ht.2 hθπ⟩
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const_ae hb
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,he] at hh
  simpa only [sub_neg_eq_add,neg_div,sub_zero,abs_of_pos pi_pos,div_mul_eq_mul_div] using hh

/-- The actual physical direct lower contour has a nonzero signed causal
front. The negative sign is the checked clockwise Jacobian, not a fitted
normalization and not an inference from a zero-potential example. -/
theorem horizon_lower_diagonal_front_limit (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    (hVi : Integrable d.V) (A : ℝ) (hA : A < 0) :
    Tendsto (fun n : ℕ => ∫ θ in (0:ℝ)..π, horizonLowerDirectDensity d n 0 A A θ)
      atTop (𝓝 (-π/2:ℂ)) := by
  have he : ∀ᶠ n : ℕ in atTop,
      max 1 (horizonOutUniformError W A) ≤ (n:ℝ)/2+1/8 ∧
        4*potentialMass d.V ≤ (n:ℝ)/2+1/8 := by
    filter_upwards [horizon_left_circle_radius_atTop.eventually_ge_atTop
      (max (max 1 (horizonOutUniformError W A)) (4*potentialMass d.V))] with n hn
    exact ⟨(le_max_left _ _).trans hn,(le_max_right _ _).trans hn⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply _root_.squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) _
    (horizon_left_circle_radius_atTop.const_div_atTop ((4*potentialMass d.V+horizonOutUniformError W A)*π))
  filter_upwards [he] with n hn
  exact horizon_lower_diagonal_front_error d W hW hdw hVi A hA n hn.1 hn.2

end RWZ
