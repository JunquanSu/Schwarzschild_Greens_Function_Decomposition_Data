import RWZ.LambertClosedPhysical

namespace RWZ
open Real Complex Set Metric Filter MeasureTheory intervalIntegral
open scoped Topology

noncomputable def lambertQuadratic (ρ : ℂ) : ℂ :=
  ∫ s : ℝ in (0:ℝ)..(1:ℝ), (s:ℂ)*Complex.exp ((s:ℂ)*ρ)

theorem lambert_quadratic_continuous : Continuous lambertQuadratic := by
  exact continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1

theorem lambert_quadratic_zero : lambertQuadratic 0 = (1/2:ℂ) := by
  unfold lambertQuadratic
  simp only [mul_zero,Complex.exp_zero,mul_one]
  rw [intervalIntegral.integral_ofReal,integral_id]
  norm_num

theorem lambert_quadratic_identity (ρ : ℂ) :
    ρ^2*lambertQuadratic ρ = 1-(1-ρ)*Complex.exp ρ := by
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ => (1-(s:ℂ)*ρ)*Complex.exp ((s:ℂ)*ρ))
      ((-ρ^2)*((s:ℂ)*Complex.exp ((s:ℂ)*ρ))) s := by
    have hq := ((hasDerivAt_id s).ofReal_comp).mul_const ρ
    convert ((hasDerivAt_const s (1:ℂ)).sub hq).mul hq.cexp using 1
    dsimp
    ring
  have h := integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := (1:ℝ))
    (fun s _ => hd s) ((by fun_prop : Continuous (fun s : ℝ => (-ρ^2)*((s:ℂ)*Complex.exp ((s:ℂ)*ρ)))).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at h
  have he : (-ρ^2)*lambertQuadratic ρ = (1-ρ)*Complex.exp ρ-1 := by
    simpa only [Complex.ofReal_zero,Complex.ofReal_one,zero_mul,one_mul,
      sub_zero,mul_one,Complex.exp_zero] using h
  calc
    _ = -((-ρ^2)*lambertQuadratic ρ) := by ring
    _ = -((1-ρ)*Complex.exp ρ-1) := by rw [he]
    _ = _ := by ring

theorem lambert_quadratic_error (ρ : ℂ) (hρ : ‖ρ‖ ≤ 1) :
    ‖lambertQuadratic ρ-(1/2:ℂ)‖ ≤ 2*‖ρ‖ := by
  have he : lambertQuadratic ρ-(1/2:ℂ) =
      ∫ s : ℝ in (0:ℝ)..(1:ℝ), (s:ℂ)*(Complex.exp ((s:ℂ)*ρ)-1) := by
    rw [←lambert_quadratic_zero]
    unfold lambertQuadratic
    have hi1 : IntervalIntegrable (fun s : ℝ => (s:ℂ)*Complex.exp ((s:ℂ)*ρ)) volume 0 1 :=
      (show Continuous (fun s : ℝ => (s:ℂ)*Complex.exp ((s:ℂ)*ρ)) by fun_prop).intervalIntegrable 0 1
    have hi0 : IntervalIntegrable (fun s : ℝ => (s:ℂ)*Complex.exp ((s:ℂ)*0)) volume 0 1 :=
      (show Continuous (fun s : ℝ => (s:ℂ)*Complex.exp ((s:ℂ)*0)) by fun_prop).intervalIntegrable 0 1
    rw [←intervalIntegral.integral_sub hi1 hi0]
    congr 1
    funext s
    simp only [mul_zero,Complex.exp_zero]
    ring
  rw [he]
  have hb (s : ℝ) (hs : s ∈ Set.uIoc (0:ℝ) 1) :
      ‖(s:ℂ)*(Complex.exp ((s:ℂ)*ρ)-1)‖ ≤ 2*‖ρ‖ := by
    simp only [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1),mem_Ioc] at hs
    have hs0 : 0 ≤ s := hs.1.le
    have hsn : ‖(s:ℂ)‖ = s := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs0]
    have hp : ‖(s:ℂ)*ρ‖ ≤ ‖ρ‖ := by
      rw [norm_mul,hsn]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    have hx := Complex.norm_exp_sub_one_le (hp.trans hρ)
    rw [norm_mul,hsn]
    calc
      _ ≤ s*(2*‖ρ‖) := mul_le_mul_of_nonneg_left (hx.trans (by linarith)) hs0
      _ ≤ 2*‖ρ‖ := mul_le_of_le_one_left (by positivity) hs.2
  have h := norm_integral_le_of_norm_le_const hb
  norm_num only [sub_zero,abs_one,mul_one] at h
  exact h

theorem lambert_quadratic_bounds (ρ : ℂ) (hρ : ‖ρ‖ ≤ 1/8) :
    1/4 ≤ ‖lambertQuadratic ρ‖ ∧ ‖lambertQuadratic ρ‖ ≤ 3/4 := by
  have hsmall : ‖ρ‖ ≤ 1 := by linarith
  have he := lambert_quadratic_error ρ hsmall
  have hl := norm_sub_norm_le (1/2:ℂ) (lambertQuadratic ρ)
  have hu := norm_sub_norm_le (lambertQuadratic ρ) (1/2:ℂ)
  rw [norm_sub_rev (1/2:ℂ)] at hl
  norm_num at hl hu
  constructor <;> linarith

theorem lambert_quadratic_norm_comparison (ρ z : ℂ) (hρ : ‖ρ‖ ≤ 1/8)
    (hinv : (1-ρ)*Complex.exp ρ = z) :
    (1/4)*‖ρ‖^2 ≤ ‖1-z‖ ∧ ‖1-z‖ ≤ (3/4)*‖ρ‖^2 := by
  have hi := lambert_quadratic_identity ρ
  rw [hinv] at hi
  have he := congrArg norm hi
  rw [norm_mul,norm_pow] at he
  have hb := lambert_quadratic_bounds ρ hρ
  constructor
  · rw [←he]
    nlinarith [mul_le_mul_of_nonneg_left hb.1 (sq_nonneg ‖ρ‖)]
  · rw [←he]
    nlinarith [mul_le_mul_of_nonneg_left hb.2 (sq_nonneg ‖ρ‖)]

theorem closed_complex_rho_critical_limit :
    Tendsto closedComplexRho (𝓝[Metric.closedBall (0:ℂ) 1] (1:ℂ)) (𝓝 0) := by
  have h := closed_complex_rho_continuous (1:ℂ) (by simp)
  change Tendsto closedComplexRho (𝓝[Metric.closedBall (0:ℂ) 1] (1:ℂ)) (𝓝 (closedComplexRho 1)) at h
  rwa [closed_complex_rho_critical] at h

/-- Quantitative square-root-scale comparison on the actual CLOSED physical
disk near the critical endpoint. Every approach is included. -/
theorem closed_physical_quadratic_scale :
    ∀ᶠ z in 𝓝[Metric.closedBall (0:ℂ) 1] (1:ℂ),
      (1/4)*‖closedComplexRho z‖^2 ≤ ‖1-z‖ ∧
        ‖1-z‖ ≤ (3/4)*‖closedComplexRho z‖^2 := by
  have hn : Tendsto (fun z => ‖closedComplexRho z‖) (𝓝[Metric.closedBall (0:ℂ) 1] (1:ℂ)) (𝓝 0) := by
    simpa only [norm_zero] using closed_complex_rho_critical_limit.norm
  have he := hn.eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/8))
  filter_upwards [he,self_mem_nhdsWithin] with z hz hzd
  apply lambert_quadratic_norm_comparison _ _ hz.le
  exact closed_complex_rho_inverse z (by simpa only [mem_closedBall,dist_zero_right] using hzd)

theorem physical_quadratic_scale :
    ∀ᶠ z in 𝓝[Metric.ball (0:ℂ) 1] (1:ℂ),
      (1/4)*‖physicalComplexRho z‖^2 ≤ ‖1-z‖ ∧
        ‖1-z‖ ≤ (3/4)*‖physicalComplexRho z‖^2 := by
  have h := closed_physical_quadratic_scale.filter_mono
    (nhdsWithin_mono (1:ℂ) ball_subset_closedBall)
  filter_upwards [h,self_mem_nhdsWithin] with z hz hzd
  rw [closed_complex_rho_eq_open z (by simpa only [mem_ball,dist_zero_right] using hzd)] at hz
  exact hz
end RWZ
