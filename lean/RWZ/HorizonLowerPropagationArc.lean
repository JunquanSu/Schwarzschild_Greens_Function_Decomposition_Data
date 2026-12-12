import RWZ.HorizonLowerPropagationKernel

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

noncomputable def horizonLowerFrequency (n : ℕ) (θ : ℝ) : ℂ :=
  ((n:ℝ)/2+1/8:ℝ)*Complex.exp (-Complex.I*(θ:ℂ))

noncomputable def horizonLowerParameter (n : ℕ) (θ : ℝ) : ℂ :=
  Complex.I*horizonLowerFrequency n θ

noncomputable def horizonLowerDirectDensity (d : PhysicalHorizonExpansion)
    (n : ℕ) (T X Y θ : ℝ) : ℂ :=
  Complex.exp ((-horizonLowerParameter n θ)*(T:ℂ))*
    horizonDirectSplit d (-horizonLowerParameter n θ) X Y*(-horizonLowerParameter n θ)

theorem horizon_lower_frequency_derivative (n : ℕ) (θ : ℝ) :
    HasDerivAt (horizonLowerFrequency n) (-Complex.I*horizonLowerFrequency n θ) θ := by
  convert (complex_horizon_exp_derivative (-Complex.I) θ).const_mul
    (((n:ℝ)/2+1/8:ℝ):ℂ) using 1
  dsimp [horizonLowerFrequency]
  ring

theorem horizon_lower_density_source_convention (d : PhysicalHorizonExpansion)
    (n : ℕ) (T X Y θ : ℝ) :
    horizonLowerDirectDensity d n T X Y θ =
      Complex.exp (-Complex.I*horizonLowerFrequency n θ*T)*
        horizonDirectSplitK d (horizonLowerFrequency n θ) X Y*
          (-Complex.I*horizonLowerFrequency n θ) := by
  simp [horizonLowerDirectDensity,horizonLowerParameter,horizonDirectSplitK]

theorem horizon_lower_parameter_continuous (n : ℕ) : Continuous (horizonLowerParameter n) := by
  unfold horizonLowerParameter horizonLowerFrequency
  fun_prop

theorem horizon_lower_parameter_norm (n : ℕ) (θ : ℝ) :
    ‖horizonLowerParameter n θ‖ = (n:ℝ)/2+1/8 := by
  unfold horizonLowerParameter horizonLowerFrequency
  rw [norm_mul,Complex.norm_I,one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : (0:ℝ)<(n:ℝ)/2+1/8)]
  simp [Complex.norm_exp,Complex.mul_re]

theorem horizon_lower_parameter_re (n : ℕ) (θ : ℝ) :
    (horizonLowerParameter n θ).re = ((n:ℝ)/2+1/8)*Real.sin θ := by
  simp [horizonLowerParameter,horizonLowerFrequency,Complex.mul_re,Complex.mul_im,Complex.exp_im]

theorem horizon_lower_parameter_positive (n : ℕ) (θ : ℝ) (hθ : θ ∈ Ioo 0 π) :
    0 < (horizonLowerParameter n θ).re := by
  rw [horizon_lower_parameter_re]
  exact mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)

theorem horizon_lower_parameter_nonresonant (n : ℕ) (θ : ℝ) :
    HorizonNonresonant (horizonLowerParameter n θ) ∧ HorizonNonresonant (-horizonLowerParameter n θ) := by
  constructor
  · intro m hm
    have hh := horizon_out_circle_nonresonant n
      (s := -horizonLowerParameter n θ) (by rw [norm_neg,horizon_lower_parameter_norm]) m
    simpa only [mul_neg,sub_neg_eq_add] using hh
  · intro m hm
    have hh := horizon_out_circle_nonresonant n (horizon_lower_parameter_norm n θ) m
    simpa only [mul_neg,sub_eq_add_neg] using hh

theorem horizon_lower_direct_density_measurable (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    (n : ℕ) (T X Y : ℝ) : Measurable (horizonLowerDirectDensity d n T X Y) := by
  have hc := horizon_lower_parameter_continuous n
  have hu := (horizon_left_canonical_curve_measurable d W hW hdw hc.neg
    (fun θ => (horizon_lower_parameter_nonresonant n θ).2) (min X Y)).1
  have hv := (horizon_left_canonical_curve_measurable d W hW hdw hc
    (fun θ => (horizon_lower_parameter_nonresonant n θ).1) (max X Y)).1
  have hg : Measurable (fun θ => horizonDirectSplit d (-horizonLowerParameter n θ) X Y) := by
    unfold horizonDirectSplit
    simp only [neg_neg]
    exact (hu.mul hv).div (measurable_const.mul hc.neg.measurable)
  have hp : Measurable (fun θ => Complex.exp ((-horizonLowerParameter n θ)*(T:ℂ))) := by fun_prop
  exact (hp.mul hg).mul hc.neg.measurable

theorem horizon_lower_direct_density_bound (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    (hVi : Integrable d.V) (A : ℝ) (hA : A < 0) (n : ℕ)
    (hlarge : max 1 (horizonOutUniformError W A) ≤ (n:ℝ)/2+1/8)
    (hQlarge : 4*potentialMass d.V ≤ (n:ℝ)/2+1/8)
    (T X Y θ : ℝ) (hθ : θ ∈ Ioo 0 π) :
    ‖horizonLowerDirectDensity d n T X Y θ‖ ≤ horizonLowerStateBound d W A*
      Real.exp (-((T-max |X-Y| (X+Y)+2*A)*((n:ℝ)/2+1/8))*Real.sin θ) := by
  let R : ℝ := (n:ℝ)/2+1/8
  let s := horizonLowerParameter n θ
  have hR : 0 < R := by dsimp [R]; positivity
  have hn : ‖s‖ = R := horizon_lower_parameter_norm n θ
  have hb := horizon_lower_left_direct_kernel_bound d W hW hdw hVi A hA n
    (horizon_lower_parameter_norm n θ) (horizon_lower_parameter_positive n θ hθ)
    (by rwa [horizon_lower_parameter_norm]) (by rwa [horizon_lower_parameter_norm]) X Y
  rw [hn] at hb
  change ‖Complex.exp ((-s)*(T:ℂ))*horizonDirectSplit d (-s) X Y*(-s)‖ ≤ _
  rw [norm_mul,norm_mul,Complex.norm_exp,norm_neg,hn]
  have hre : ((-s)*(T:ℂ)).re = -s.re*T := by simp [Complex.mul_re]
  rw [hre]
  calc
    _ ≤ Real.exp (-s.re*T)*((horizonLowerStateBound d W A/R)*
        Real.exp (s.re*(max |X-Y| (X+Y)-2*A)))*R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le) hR.le
    _ = horizonLowerStateBound d W A*(Real.exp (-s.re*T)*
        Real.exp (s.re*(max |X-Y| (X+Y)-2*A))) := by field_simp; ring
    _ = _ := by rw [←Real.exp_add,horizon_lower_parameter_re]; congr 2; ring

theorem horizon_lower_direct_intervalIntegrable (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    (hVi : Integrable d.V) (A : ℝ) (hA : A < 0) (n : ℕ)
    (hlarge : max 1 (horizonOutUniformError W A) ≤ (n:ℝ)/2+1/8)
    (hQlarge : 4*potentialMass d.V ≤ (n:ℝ)/2+1/8)
    (T X Y : ℝ) (hT : 0 ≤ T-max |X-Y| (X+Y)+2*A) :
    IntervalIntegrable (horizonLowerDirectDensity d n T X Y) volume 0 π := by
  have hK : 0 ≤ horizonLowerStateBound d W A := by linarith [horizon_lower_state_bound_ge_two d W hA]
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le]
  have hc : IntegrableOn (fun _ : ℝ => horizonLowerStateBound d W A) (Ioo 0 π) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le).mp intervalIntegrable_const
  apply hc.mono' (horizon_lower_direct_density_measurable d W hW hdw n T X Y).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  apply (horizon_lower_direct_density_bound d W hW hdw hVi A hA n hlarge hQlarge T X Y θ hθ).trans
  apply mul_le_of_le_one_right hK
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg hT (by positivity)))
    (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le)

theorem horizon_lower_direct_absolute_arc_bound (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    (hVi : Integrable d.V) (A : ℝ) (hA : A < 0) (n : ℕ)
    (hlarge : max 1 (horizonOutUniformError W A) ≤ (n:ℝ)/2+1/8)
    (hQlarge : 4*potentialMass d.V ≤ (n:ℝ)/2+1/8)
    (T X Y : ℝ) (hT : 0 < T-max |X-Y| (X+Y)+2*A) :
    (∫ θ in (0:ℝ)..π, ‖horizonLowerDirectDensity d n T X Y θ‖) ≤
      (horizonLowerStateBound d W A*π/(T-max |X-Y| (X+Y)+2*A))/((n:ℝ)/2+1/8) := by
  have hi := horizon_lower_direct_intervalIntegrable d W hW hdw hVi A hA n hlarge hQlarge T X Y hT.le
  have hK : 0 ≤ horizonLowerStateBound d W A := by linarith [horizon_lower_state_bound_ge_two d W hA]
  calc
    _ ≤ ∫ θ in (0:ℝ)..π, horizonLowerStateBound d W A*
        Real.exp (-((T-max |X-Y| (X+Y)+2*A)*((n:ℝ)/2+1/8))*Real.sin θ) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo pi_pos.le hi.norm
        (by apply Continuous.intervalIntegrable; fun_prop)
      intro θ hθ
      exact horizon_lower_direct_density_bound d W hW hdw hVi A hA n hlarge hQlarge T X Y θ hθ
    _ = horizonLowerStateBound d W A*(∫ θ in (0:ℝ)..π,
        Real.exp (-((T-max |X-Y| (X+Y)+2*A)*((n:ℝ)/2+1/8))*Real.sin θ)) :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ horizonLowerStateBound d W A*(π/((T-max |X-Y| (X+Y)+2*A)*((n:ℝ)/2+1/8))) :=
      mul_le_mul_of_nonneg_left (jordan_bound _ (mul_pos hT (by positivity))) hK
    _ = _ := by rw [div_div]; ring

end RWZ
