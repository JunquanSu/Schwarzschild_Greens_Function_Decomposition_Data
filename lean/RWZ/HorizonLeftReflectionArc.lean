import RWZ.HorizonLeftReflectionMeasurable

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

noncomputable def horizonLeftReflectionConstant (d : PhysicalHorizonExpansion) (W : ℂ → ℂ) (A : ℝ) : ℝ :=
  16*(5*potentialMass d.V+horizonOutUniformError W A)

noncomputable def horizonLeftReflectedDensity (d : PhysicalHorizonExpansion)
    (n : ℕ) (T X Y θ : ℝ) : ℂ :=
  Complex.exp (horizonLeftCircle n θ*(T:ℂ))*
    horizonUpperReflectedSplit d (horizonLeftCircle n θ) X Y*(-horizonLeftCircle n θ)

theorem horizon_left_density_source_convention (d : PhysicalHorizonExpansion) (n : ℕ)
    (T X Y θ : ℝ) :
    horizonLeftReflectedDensity d n T X Y θ =
      Complex.exp (-Complex.I*clippedCircle ((n:ℝ)/2+1/8) θ*T)*
        horizonUpperReflectedSplitK d (clippedCircle ((n:ℝ)/2+1/8) θ) X Y*
          (Complex.I*clippedCircle ((n:ℝ)/2+1/8) θ) := by
  simp [horizonLeftReflectedDensity,horizonUpperReflectedSplitK,horizonLeftCircle]

theorem horizon_left_reflection_constant_nonnegative (d : PhysicalHorizonExpansion) (W : ℂ → ℂ) (A : ℝ) :
    0 ≤ horizonLeftReflectionConstant d W A := by
  have hQ : 0 ≤ potentialMass d.V := integral_nonneg fun x => abs_nonneg _
  have hE := horizon_out_uniform_error_nonnegative W A
  dsimp [horizonLeftReflectionConstant]
  positivity

theorem horizon_left_density_bound (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    (hVi : Integrable d.V) (A : ℝ) (hA : A < 0) (n : ℕ)
    (hlarge : max 1 (horizonOutUniformError W A) ≤ (n:ℝ)/2+1/8)
    (hQlarge : 4*potentialMass d.V ≤ (n:ℝ)/2+1/8) (T X Y θ : ℝ) (hθ : θ ∈ Ioo 0 π) :
    ‖horizonLeftReflectedDensity d n T X Y θ‖ ≤
      (horizonLeftReflectionConstant d W A/((n:ℝ)/2+1/8))*
        Real.exp (-((2*A-T-X-Y)*((n:ℝ)/2+1/8))*Real.sin θ) := by
  let R : ℝ := (n:ℝ)/2+1/8
  let s := horizonLeftCircle n θ
  have hR : 0 < R := by dsimp [R]; positivity
  have hn : ‖s‖ = R := horizon_left_circle_norm n θ
  have hre : s.re = R*Real.sin θ := horizon_left_circle_re n θ ⟨hθ.1.le,hθ.2.le⟩
  have hb := horizon_left_reflected_exponential_bound d W hW hdw hVi A hA n
    (horizon_left_circle_norm n θ) (horizon_left_circle_positive n θ hθ)
    (by rwa [horizon_left_circle_norm]) (by rwa [horizon_left_circle_norm]) X Y
  rw [hn] at hb
  change ‖Complex.exp (s*(T:ℂ))*horizonUpperReflectedSplit d s X Y*(-s)‖ ≤ _
  rw [norm_mul,norm_mul,Complex.norm_exp,norm_neg,hn]
  have hrep : (s*(T:ℂ)).re = s.re*T := by simp [Complex.mul_re]
  rw [hrep]
  calc
    _ ≤ Real.exp (s.re*T)*((horizonLeftReflectionConstant d W A/R^2)*
        Real.exp (s.re*(X+Y-2*A)))*R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le) hR.le
    _ = (horizonLeftReflectionConstant d W A/R)*
        (Real.exp (s.re*T)*Real.exp (s.re*(X+Y-2*A))) := by field_simp; ring
    _ = _ := by rw [←Real.exp_add,hre]; congr 2; ring

theorem horizon_left_density_intervalIntegrable (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    (hVi : Integrable d.V) (A : ℝ) (hA : A < 0) (n : ℕ)
    (hlarge : max 1 (horizonOutUniformError W A) ≤ (n:ℝ)/2+1/8)
    (hQlarge : 4*potentialMass d.V ≤ (n:ℝ)/2+1/8)
    (T X Y : ℝ) (hT : T+X+Y ≤ 2*A) :
    IntervalIntegrable (horizonLeftReflectedDensity d n T X Y) volume 0 π := by
  have hsp : 0 < (horizonLeftCircle n (π/2)).re :=
    horizon_left_circle_positive n (π/2) ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  have hQ : potentialMass d.V < (n:ℝ)/2+1/8 := by
    have hh := horizon_left_mass_domain d.V hsp
      (by rwa [horizon_left_circle_norm] : 4*potentialMass d.V ≤ ‖horizonLeftCircle n (π/2)‖)
    rwa [horizon_left_circle_norm] at hh
  have hm := horizon_left_reflected_arc_measurable d W hW hdw hVi n hQ X Y
  have hp : Measurable (fun θ => Complex.exp (horizonLeftCircle n θ*(T:ℂ))) := by
    have hc := horizon_left_circle_continuous n
    fun_prop
  have hj : Measurable (fun θ => -horizonLeftCircle n θ) := (horizon_left_circle_continuous n).neg.measurable
  have hmeas : AEStronglyMeasurable (horizonLeftReflectedDensity d n T X Y)
      (volume.restrict (Ioo 0 π)) := (hp.aestronglyMeasurable.mul hm).mul hj.aestronglyMeasurable
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le]
  have hc : IntegrableOn (fun _ : ℝ => horizonLeftReflectionConstant d W A/((n:ℝ)/2+1/8))
      (Ioo 0 π) := (intervalIntegrable_iff_integrableOn_Ioo_of_le pi_pos.le).mp intervalIntegrable_const
  apply hc.mono' hmeas
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  apply (horizon_left_density_bound d W hW hdw hVi A hA n hlarge hQlarge T X Y θ hθ).trans
  apply mul_le_of_le_one_right (div_nonneg (horizon_left_reflection_constant_nonnegative d W A) (by positivity))
  apply Real.exp_le_one_iff.mpr
  have hh := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le
  have hR : 0 < (n:ℝ)/2+1/8 := by positivity
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg (by linarith : 0 ≤ 2*A-T-X-Y) hR.le)) hh

theorem horizon_left_absolute_arc_bound (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    (hVi : Integrable d.V) (A : ℝ) (hA : A < 0) (n : ℕ)
    (hlarge : max 1 (horizonOutUniformError W A) ≤ (n:ℝ)/2+1/8)
    (hQlarge : 4*potentialMass d.V ≤ (n:ℝ)/2+1/8)
    (T X Y : ℝ) (hT : T+X+Y ≤ 2*A) :
    (∫ θ in (0:ℝ)..π, ‖horizonLeftReflectedDensity d n T X Y θ‖) ≤
      π*horizonLeftReflectionConstant d W A/((n:ℝ)/2+1/8) := by
  have hi := horizon_left_density_intervalIntegrable d W hW hdw hVi A hA n hlarge hQlarge T X Y hT
  calc
    _ ≤ ∫ θ in (0:ℝ)..π, horizonLeftReflectionConstant d W A/((n:ℝ)/2+1/8) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo pi_pos.le hi.norm intervalIntegrable_const
      intro θ hθ
      apply (horizon_left_density_bound d W hW hdw hVi A hA n hlarge hQlarge T X Y θ hθ).trans
      apply mul_le_of_le_one_right (div_nonneg (horizon_left_reflection_constant_nonnegative d W A) (by positivity))
      apply Real.exp_le_one_iff.mpr
      have hh := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2.le
      have hR : 0 < (n:ℝ)/2+1/8 := by positivity
      exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg (by linarith : 0 ≤ 2*A-T-X-Y) hR.le)) hh
    _ = _ := by simp

theorem horizon_left_absolute_arc_jordan_bound (d : PhysicalHorizonExpansion) (W : ℂ → ℂ)
    (hW : AnalyticOnNhd ℂ W (Metric.ball 0 1)) (hdw : d.w = physicalTaylorCoeff W)
    (hVi : Integrable d.V) (A : ℝ) (hA : A < 0) (n : ℕ)
    (hlarge : max 1 (horizonOutUniformError W A) ≤ (n:ℝ)/2+1/8)
    (hQlarge : 4*potentialMass d.V ≤ (n:ℝ)/2+1/8)
    (T X Y : ℝ) (hT : T+X+Y < 2*A) :
    (∫ θ in (0:ℝ)..π, ‖horizonLeftReflectedDensity d n T X Y θ‖) ≤
      π*horizonLeftReflectionConstant d W A/((2*A-T-X-Y)*((n:ℝ)/2+1/8)^2) := by
  have hi := horizon_left_density_intervalIntegrable d W hW hdw hVi A hA n hlarge hQlarge T X Y hT.le
  let R : ℝ := (n:ℝ)/2+1/8
  have hR : 0 < R := by dsimp [R]; positivity
  have hδ : 0 < 2*A-T-X-Y := by linarith
  have hC := horizon_left_reflection_constant_nonnegative d W A
  calc
    _ ≤ ∫ θ in (0:ℝ)..π, (horizonLeftReflectionConstant d W A/R)*
        Real.exp (-((2*A-T-X-Y)*R)*Real.sin θ) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo pi_pos.le hi.norm
        (by apply Continuous.intervalIntegrable; fun_prop)
      intro θ hθ
      exact horizon_left_density_bound d W hW hdw hVi A hA n hlarge hQlarge T X Y θ hθ
    _ = (horizonLeftReflectionConstant d W A/R)*
        (∫ θ in (0:ℝ)..π, Real.exp (-((2*A-T-X-Y)*R)*Real.sin θ)) :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ (horizonLeftReflectionConstant d W A/R)*(π/((2*A-T-X-Y)*R)) :=
      mul_le_mul_of_nonneg_left (jordan_bound _ (mul_pos hδ hR)) (by positivity)
    _ = _ := by field_simp; ring

end RWZ
