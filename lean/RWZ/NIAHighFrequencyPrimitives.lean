import RWZ.NIAHighFrequencyModels

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter MeasureTheory
open scoped Topology

/-- Real-log form of the printed artanh primitive. Its two log arguments
are proved positive on the WHOLE real line before differentiation. -/
noncomputable def rightPrimitive (θ : ℝ) : ℝ :=
  (Real.log (2+sqrt 3*Real.sin θ)-Real.log (2-sqrt 3*Real.sin θ))/(4*Real.pi*sqrt 3)
noncomputable def crossPrimitive (θ : ℝ) : ℝ :=
  Real.log (modelDenominator θ)/(6*Real.pi)
noncomputable def leftPrimitive (θ : ℝ) : ℝ :=
  (4/3:ℝ)*rightPrimitive θ-Real.sin θ/(3*Real.pi)
noncomputable def primitive (c : Channel) (θ : ℝ) : ℝ :=
  match c with
  | .right => rightPrimitive θ
  | .cross => crossPrimitive θ
  | .left => leftPrimitive θ

theorem root_three_bounds : (0:ℝ) < sqrt 3 ∧ sqrt 3 < 2 := by
  have hs := sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor
  · exact sqrt_pos.mpr (by norm_num)
  · nlinarith [sqrt_nonneg (3:ℝ)]

theorem log_argument_bounds (θ : ℝ) :
    0 < 2+sqrt 3*Real.sin θ ∧ 0 < 2-sqrt 3*Real.sin θ ∧
    2-sqrt 3 ≤ 2+sqrt 3*Real.sin θ ∧ 2+sqrt 3*Real.sin θ ≤ 2+sqrt 3 ∧
    2-sqrt 3 ≤ 2-sqrt 3*Real.sin θ ∧ 2-sqrt 3*Real.sin θ ≤ 2+sqrt 3 := by
  have hs := abs_le.mp (Real.abs_sin_le_one θ)
  have hl := mul_le_mul_of_nonneg_left hs.1 root_three_bounds.1.le
  have hu := mul_le_mul_of_nonneg_left hs.2 root_three_bounds.1.le
  have ht := root_three_bounds.2
  constructor
  · nlinarith only [hl,ht]
  constructor
  · nlinarith only [hu,ht]
  constructor
  · nlinarith only [hl]
  constructor
  · nlinarith only [hu]
  exact ⟨by nlinarith only [hu],by nlinarith only [hl]⟩

theorem log_argument_product (θ : ℝ) :
    (2+sqrt 3*Real.sin θ)*(2-sqrt 3*Real.sin θ)=modelDenominator θ := by
  calc
    _ = 4-(sqrt (3:ℝ))^2*(Real.sin θ)^2 := by ring
    _ = 4-3*(Real.sin θ)^2 := by rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    _ = _ := by unfold modelDenominator; nlinarith [Real.sin_sq_add_cos_sq θ]

theorem right_primitive_derivative (θ : ℝ) :
    HasDerivAt rightPrimitive (coefficient .right θ) θ := by
  have hs := (Real.hasDerivAt_sin θ).const_mul (sqrt 3)
  have hp := (hs.const_add 2).log (log_argument_bounds θ).1.ne'
  have hm := (hs.const_sub 2).log (log_argument_bounds θ).2.1.ne'
  convert (hp.sub hm).div_const (4*Real.pi*sqrt 3) using 1
  symm
  change ((sqrt 3*Real.cos θ)/(2+sqrt 3*Real.sin θ)-
    (-(sqrt 3*Real.cos θ))/(2-sqrt 3*Real.sin θ))/(4*Real.pi*sqrt 3)=
      Real.cos θ/(Real.pi*modelDenominator θ)
  rw [←log_argument_product]
  field_simp [(log_argument_bounds θ).1.ne',(log_argument_bounds θ).2.1.ne',
    Real.pi_ne_zero,root_three_bounds.1.ne']
  ring

theorem cross_primitive_derivative (θ : ℝ) :
    HasDerivAt crossPrimitive (coefficient .cross θ) θ := by
  have hd := (((Real.hasDerivAt_cos θ).pow 2).const_mul 3).const_add 1
  have hl := hd.log (model_denominator_positive θ).ne'
  convert hl.div_const (6*Real.pi) using 1
  unfold coefficient numerator modelDenominator
  field_simp [Real.pi_ne_zero,(model_denominator_positive θ).ne']
  ring

theorem left_primitive_derivative (θ : ℝ) :
    HasDerivAt leftPrimitive (coefficient .left θ) θ := by
  have hd := ((right_primitive_derivative θ).const_mul (4/3:ℝ)).sub
    ((Real.hasDerivAt_sin θ).div_const (3*Real.pi))
  convert hd using 1
  unfold coefficient numerator modelDenominator
  have hs : (Real.sin θ)^2=1-(Real.cos θ)^2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [hs]
  field_simp [Real.pi_ne_zero,(model_denominator_positive θ).ne']
  ring

theorem primitive_derivative (c : Channel) (θ : ℝ) :
    HasDerivAt (primitive c) (coefficient c θ) θ := by
  cases c
  · exact right_primitive_derivative θ
  · exact cross_primitive_derivative θ
  · exact left_primitive_derivative θ

theorem primitive_continuous (c : Channel) : Continuous (primitive c) :=
  continuous_iff_continuousAt.mpr (fun θ => (primitive_derivative c θ).continuousAt)

theorem primitive_periodic (c : Channel) : Function.Periodic (primitive c) (2*Real.pi) := by
  intro θ
  cases c <;> simp [primitive,rightPrimitive,crossPrimitive,leftPrimitive,modelDenominator,
    Real.sin_add_two_pi,Real.cos_add_two_pi]

theorem coefficient_zero_mean (c : Channel) :
    (∫ θ in (0:ℝ)..(2*Real.pi), coefficient c θ)=0 := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ => primitive_derivative c θ) ((coefficient_continuous c).intervalIntegrable 0 (2*Real.pi))
  have hp := primitive_periodic c 0
  simp only [zero_add] at hp
  rw [he,hp,sub_self]

end RWZ.NIAHighFrequency
