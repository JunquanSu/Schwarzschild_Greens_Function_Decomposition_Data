import RWZ.Dirichlet
import RWZ.NIADensityReal

/-! Source: readable manuscript, periodic/fourdelays/primitives, lines880–935.
These are the exact printed models. Actual full-cut admission is separate
and will consume the gap-free physical hatH/Ahat, never a 1/sin bound. -/
namespace RWZ.NIAHighFrequency
open Real Complex Set Filter MeasureTheory
open scoped Topology

inductive Channel
  | right | cross | left
  deriving DecidableEq

noncomputable def modelDenominator (θ : ℝ) : ℝ := 1+3*(Real.cos θ)^2
noncomputable def modelWaveDenominator (θ : ℝ) : ℂ :=
  (Real.sin θ:ℂ)-2*Complex.I*(Real.cos θ:ℂ)
noncomputable def numerator (c : Channel) (θ : ℝ) : ℝ :=
  match c with
  | .right => Real.cos θ
  | .cross => -Real.sin θ*Real.cos θ
  | .left => (Real.sin θ)^2*Real.cos θ
noncomputable def coefficient (c : Channel) (θ : ℝ) : ℝ :=
  numerator c θ/(Real.pi*modelDenominator θ)

theorem model_denominator_bounds (θ : ℝ) :
    1 ≤ modelDenominator θ ∧ modelDenominator θ ≤ 4 := by
  have hcos := Real.abs_cos_le_one θ
  have hs : (Real.cos θ)^2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr hcos
  unfold modelDenominator
  constructor <;> nlinarith [sq_nonneg (Real.cos θ)]

theorem model_denominator_positive (θ : ℝ) : 0 < modelDenominator θ :=
  lt_of_lt_of_le zero_lt_one (model_denominator_bounds θ).1

theorem model_wave_denominator_rows (θ : ℝ) :
    (modelWaveDenominator θ).re=Real.sin θ ∧
      (modelWaveDenominator θ).im= -2*Real.cos θ := by
  constructor <;> simp only [modelWaveDenominator,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  all_goals norm_num

theorem model_wave_denominator_norm (θ : ℝ) :
    ‖modelWaveDenominator θ‖^2=modelDenominator θ := by
  rw [Complex.sq_norm,Complex.normSq_apply,
    (model_wave_denominator_rows θ).1,(model_wave_denominator_rows θ).2]
  unfold modelDenominator
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem model_wave_denominator_lower (θ : ℝ) : 1 ≤ ‖modelWaveDenominator θ‖ := by
  have hh := (model_denominator_bounds θ).1
  rw [←model_wave_denominator_norm] at hh
  nlinarith [norm_nonneg (modelWaveDenominator θ)]

theorem numerator_bound (c : Channel) (θ : ℝ) : |numerator c θ| ≤ 1 := by
  have hs := Real.abs_sin_le_one θ
  have hc := Real.abs_cos_le_one θ
  cases c with
  | right => exact hc
  | cross =>
    rw [numerator,abs_mul,abs_neg]
    exact (mul_le_mul hs hc (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  | left =>
    rw [numerator,abs_mul,abs_pow]
    have hsq := pow_le_pow_left₀ (abs_nonneg (Real.sin θ)) hs 2
    exact (mul_le_mul hsq hc (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem coefficient_bound (c : Channel) (θ : ℝ) : |coefficient c θ| ≤ 1/Real.pi := by
  have hd : 0 < Real.pi*modelDenominator θ := mul_pos Real.pi_pos (model_denominator_positive θ)
  rw [coefficient,abs_div,abs_of_pos hd]
  calc
    _ ≤ 1/(Real.pi*modelDenominator θ) := div_le_div_of_nonneg_right (numerator_bound c θ) hd.le
    _ ≤ 1/Real.pi := div_le_div_of_nonneg_left (by norm_num) Real.pi_pos
      (le_mul_of_one_le_right Real.pi_pos.le (model_denominator_bounds θ).1)

theorem denominator_continuous : Continuous modelDenominator := by
  unfold modelDenominator
  fun_prop

theorem numerator_continuous (c : Channel) : Continuous (numerator c) := by
  cases c <;> unfold numerator <;> fun_prop

theorem coefficient_continuous (c : Channel) : Continuous (coefficient c) :=
  (numerator_continuous c).div (continuous_const.mul denominator_continuous)
    (fun θ => (mul_pos Real.pi_pos (model_denominator_positive θ)).ne')

theorem denominator_periodic : Function.Periodic modelDenominator (2*Real.pi) := by
  intro θ
  simp [modelDenominator,Real.cos_add_two_pi]

theorem numerator_periodic (c : Channel) : Function.Periodic (numerator c) (2*Real.pi) := by
  intro θ
  cases c <;> simp [numerator,Real.sin_add_two_pi,Real.cos_add_two_pi]

theorem coefficient_periodic (c : Channel) : Function.Periodic (coefficient c) (2*Real.pi) := by
  intro θ
  simp only [coefficient,numerator_periodic c θ,denominator_periodic θ]

end RWZ.NIAHighFrequency
