import RWZ.HorizonLeftReflectionBound

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

/-- Pointwise convergent actual Euler sums along a continuous nonresonant
parameter curve. No contour measurability premise is assumed. -/
theorem horizon_left_euler_curve_measurable {W : ℂ → ℂ}
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) {γ : ℝ → ℂ} (hc : Continuous γ)
    (hn : ∀ (θ : ℝ) (m : ℕ), 0 < m → (m:ℂ)+2*γ θ ≠ 0) (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Measurable (fun θ => physicalFrobeniusEulerSum (physicalTaylorCoeff W) (γ θ) k z) := by
  have hm (m : ℕ) : Measurable (fun θ => (m:ℂ)^k*
      physicalFrobeniusCoeff (physicalTaylorCoeff W) (γ θ) m*z^m) := by
    have hf : Continuous (fun θ => physicalFrobeniusCoeff (physicalTaylorCoeff W) (γ θ) m) := by
      apply continuous_iff_continuousAt.mpr
      intro θ
      exact (physical_frobenius_coeff_analytic _ m (γ θ) (fun j hj _ => hn θ j hj)).continuousAt.comp hc.continuousAt
    exact ((continuous_const.mul hf).mul continuous_const).measurable
  apply measurable_of_tendsto_metrizable
    (fun N => Finset.measurable_sum (Finset.range N) (fun m _ => hm m))
  apply tendsto_pi_nhds.mpr
  intro θ
  have hs : Summable (fun m : ℕ => (m:ℂ)^k*
      physicalFrobeniusCoeff (physicalTaylorCoeff W) (γ θ) m*z^m) := by
    apply Summable.of_norm
    simpa only [norm_mul,norm_pow,Complex.norm_natCast,neg_neg] using
      horizon_out_weighted_coefficients_summable hW (-γ θ) (norm_nonneg z) hz k
  exact hs.hasSum.tendsto_sum_nat

/-- Both components of the actual globally propagated canonical family
are measurable on each full common circle, including the real endcaps. -/
theorem horizon_left_canonical_curve_measurable (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    {γ : ℝ → ℂ} (hc : Continuous γ)
    (hn : ∀ (θ : ℝ) (m : ℕ), 0 < m → (m:ℂ)+2*γ θ ≠ 0) (X : ℝ) :
    Measurable (fun θ => canonicalHorizon d (γ θ) X) ∧
      Measurable (fun θ => deriv (canonicalHorizon d (γ θ)) X) := by
  let a := horizonExpansionAnchor d
  have ha : a < 0 := by
    dsimp [a,horizonExpansionAnchor,horizonExpansionEnd]
    linarith [min_le_left (0:ℝ) (Real.log d.R⁻¹)]
  have hz : ‖-Complex.exp (a:ℂ)‖ < 1 := by
    simpa [Complex.norm_exp] using Real.exp_lt_one_iff.mpr ha
  have hF := horizon_left_euler_curve_measurable hW hc hn 0 hz
  have hJ := horizon_left_euler_curve_measurable hW hc hn 1 hz
  have hExp : Measurable (fun θ => Complex.exp (γ θ*(a:ℂ))) := by fun_prop
  have hinit : Measurable (fun θ =>
      (physicalFrobeniusHorizon d.w (γ θ) a,physicalFrobeniusHorizonState d.w (γ θ) a)) := by
    rw [hdw]
    exact (hExp.mul hF).prodMk (hExp.mul ((hc.measurable.mul hF).add hJ))
  have hP : Measurable (fun θ => physicalRadialPropagator d.V (γ θ) a X) :=
    ((physical_radial_propagator_entire d.continuous a X).continuous.comp hc).measurable
  have happ : Continuous (fun p : (RadialState →L[ℂ] RadialState) × RadialState => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hstate := happ.measurable.comp (hP.prodMk hinit)
  refine ⟨hstate.fst,?_⟩
  have he : (fun θ => deriv (canonicalHorizon d (γ θ)) X) =
      (fun θ => (continuedHorizonState d.V d.w a (γ θ) X).2) := by
    funext θ
    exact (continued_horizon_derivative d.continuous d.w a (γ θ) X).deriv
  rw [he]
  exact hstate.snd

noncomputable def horizonLeftCircle (n : ℕ) (θ : ℝ) : ℂ :=
  -Complex.I*clippedCircle ((n:ℝ)/2+1/8) θ

theorem horizon_left_circle_continuous (n : ℕ) : Continuous (horizonLeftCircle n) := by
  unfold horizonLeftCircle clippedCircle upperCircle clippedAngle
  fun_prop

theorem horizon_left_circle_norm (n : ℕ) (θ : ℝ) :
    ‖horizonLeftCircle n θ‖ = (n:ℝ)/2+1/8 := by
  simp only [horizonLeftCircle,norm_mul,norm_neg,Complex.norm_I,one_mul,clippedCircle,
    upper_circle_norm,abs_of_pos (by positivity : (0:ℝ)<(n:ℝ)/2+1/8)]

theorem horizon_left_circle_re (n : ℕ) (θ : ℝ) (hθ : θ ∈ Icc 0 π) :
    (horizonLeftCircle n θ).re = ((n:ℝ)/2+1/8)*Real.sin θ := by
  unfold horizonLeftCircle clippedCircle upperCircle
  rw [clipped_angle_eq θ hθ]
  simp [Complex.mul_re,Complex.mul_im,Complex.exp_im]

theorem horizon_left_circle_positive (n : ℕ) (θ : ℝ) (hθ : θ ∈ Ioo 0 π) :
    0 < (horizonLeftCircle n θ).re := by
  rw [horizon_left_circle_re n θ ⟨hθ.1.le,hθ.2.le⟩]
  exact mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)

theorem horizon_left_circle_nonresonant (n : ℕ) (θ : ℝ) :
    HorizonNonresonant (horizonLeftCircle n θ) ∧ HorizonNonresonant (-horizonLeftCircle n θ) := by
  constructor
  · intro m hm
    have hh := horizon_out_circle_nonresonant n
      (s := -horizonLeftCircle n θ) (by rw [norm_neg,horizon_left_circle_norm]) m
    simpa only [mul_neg,sub_neg_eq_add] using hh
  · intro m hm
    have hh := horizon_out_circle_nonresonant n (horizon_left_circle_norm n θ) m
    simpa only [mul_neg,sub_eq_add_neg] using hh

/-- Measurability of the actual coefficient-defined reflected split on the
interior arc. The endpoint values will be discarded by the atomless measure. -/
theorem horizon_left_reflected_arc_measurable (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    (hVi : Integrable d.V) (n : ℕ) (hQ : potentialMass d.V < (n:ℝ)/2+1/8) (X Y : ℝ) :
    AEStronglyMeasurable (fun θ => horizonUpperReflectedSplit d (horizonLeftCircle n θ) X Y)
      (volume.restrict (Ioo 0 π)) := by
  let γ := horizonLeftCircle n
  have hc := horizon_left_circle_continuous n
  have hdom (θ : ℝ) (hθ : θ ∈ Ioo 0 π) : γ θ ∈ complexHorizonDomain d.V :=
    ⟨horizon_left_circle_positive n θ hθ,by rw [horizon_left_circle_norm]; exact hQ⟩
  have hcan (x : ℝ) := horizon_left_canonical_curve_measurable d W hW hdw hc
    (fun θ => (horizon_left_circle_nonresonant n θ).1) x
  have hcanm (x : ℝ) := horizon_left_canonical_curve_measurable d W hW hdw hc.neg
    (fun θ => (horizon_left_circle_nonresonant n θ).2) x
  have hu : ContinuousOn (fun θ => horizonUpperUP d.V (γ θ) 0) (Ioo 0 π) := by
    intro θ hθ
    exact ((horizon_upper_up_analytic hVi (hdom θ hθ) 0).continuousAt.comp hc.continuousAt).continuousWithinAt
  have hup : ContinuousOn (fun θ => horizonUpperUPprime d.V (γ θ) 0) (Ioo 0 π) := by
    intro θ hθ
    exact ((horizon_upper_upprime_analytic hVi d.continuous (hdom θ hθ) 0).continuousAt.comp hc.continuousAt).continuousWithinAt
  have hdu : AEStronglyMeasurable (fun θ => deriv (horizonUpperUP d.V (γ θ)) 0)
      (volume.restrict (Ioo 0 π)) := by
    apply (hup.aestronglyMeasurable measurableSet_Ioo).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact (horizon_upper_up_derivative hVi d.continuous (hdom θ hθ) 0).deriv.symm
  have hU := hu.aestronglyMeasurable (μ := volume) measurableSet_Ioo
  have hA := (((hcan 0).1.aemeasurable.mul hdu.aemeasurable).sub
    ((hcan 0).2.aemeasurable.mul hU.aemeasurable)).div
      ((hc.measurable.const_mul (-2)).aemeasurable)
  have hB := ((hU.aemeasurable.mul (hcanm 0).2.aemeasurable).sub
    (hdu.aemeasurable.mul (hcanm 0).1.aemeasurable)).div
      ((hc.measurable.const_mul (-2)).aemeasurable)
  exact ((((hB.div hA).mul (hcan X).1.aemeasurable).mul
    (hcan Y).1.aemeasurable).div ((hc.measurable.const_mul (-2)).aemeasurable)).aestronglyMeasurable

end RWZ
