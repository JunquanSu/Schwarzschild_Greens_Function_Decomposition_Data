import RWZ.NIAHighFrequencyPrimitives

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter MeasureTheory
open scoped Topology

noncomputable def logarithmBound : ℝ :=
  |Real.log (2-sqrt 3)|+|Real.log (2+sqrt 3)|
noncomputable def rightPrimitiveBound : ℝ :=
  2*logarithmBound/(4*Real.pi*sqrt 3)
noncomputable def crossPrimitiveBound : ℝ := Real.log 4/(6*Real.pi)
noncomputable def leftPrimitiveBound : ℝ :=
  (4/3:ℝ)*rightPrimitiveBound+1/(3*Real.pi)
noncomputable def primitiveBound (c : Channel) : ℝ :=
  match c with
  | .right => rightPrimitiveBound
  | .cross => crossPrimitiveBound
  | .left => leftPrimitiveBound

theorem log_absolute_bound {a b x : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    |Real.log x| ≤ |Real.log a|+|Real.log b| := by
  have hl := Real.log_le_log ha hax
  have hu := Real.log_le_log (ha.trans_le hax) hxb
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (Real.log a),abs_nonneg (Real.log b)]
  · linarith [le_abs_self (Real.log b),abs_nonneg (Real.log a)]

theorem right_primitive_bound (θ : ℝ) : |rightPrimitive θ| ≤ rightPrimitiveBound := by
  rcases log_argument_bounds θ with ⟨_,_,hlp,hup,hlm,hum⟩
  have ha : 0 < 2-sqrt (3:ℝ) := by linarith [root_three_bounds.2]
  have hp := log_absolute_bound ha hlp hup
  have hm := log_absolute_bound ha hlm hum
  have ht : |Real.log (2+sqrt 3*Real.sin θ)-Real.log (2-sqrt 3*Real.sin θ)| ≤
      |Real.log (2+sqrt 3*Real.sin θ)|+|Real.log (2-sqrt 3*Real.sin θ)| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le (Real.log (2+sqrt 3*Real.sin θ)) (Real.log (2-sqrt 3*Real.sin θ))
  have hb := ht.trans
    (add_le_add hp hm)
  rw [rightPrimitive,abs_div,abs_of_pos (by positivity : 0 < 4*Real.pi*sqrt (3:ℝ))]
  exact (div_le_div_of_nonneg_right hb (by positivity)).trans_eq (by unfold rightPrimitiveBound logarithmBound; ring)

theorem cross_primitive_bound (θ : ℝ) : |crossPrimitive θ| ≤ crossPrimitiveBound := by
  have hl : 0 ≤ Real.log (modelDenominator θ) := Real.log_nonneg (model_denominator_bounds θ).1
  have hu : Real.log (modelDenominator θ) ≤ Real.log 4 :=
    Real.log_le_log (model_denominator_positive θ) (model_denominator_bounds θ).2
  rw [crossPrimitive,abs_div,abs_of_nonneg hl,abs_of_pos (by positivity : (0:ℝ)<6*Real.pi)]
  exact div_le_div_of_nonneg_right hu (by positivity)

theorem left_primitive_bound (θ : ℝ) : |leftPrimitive θ| ≤ leftPrimitiveBound := by
  have hr := right_primitive_bound θ
  have hs : |Real.sin θ/(3*Real.pi)| ≤ 1/(3*Real.pi) := by
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<3*Real.pi)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one θ) (by positivity)
  unfold leftPrimitive
  calc
    _ ≤ |(4/3:ℝ)*rightPrimitive θ|+|Real.sin θ/(3*Real.pi)| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le ((4/3:ℝ)*rightPrimitive θ) (Real.sin θ/(3*Real.pi))
    _ ≤ (4/3:ℝ)*rightPrimitiveBound+1/(3*Real.pi) := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4/3)]
      exact add_le_add (mul_le_mul_of_nonneg_left hr (by norm_num)) hs
    _ = leftPrimitiveBound := rfl

theorem primitive_bound (c : Channel) (θ : ℝ) : |primitive c θ| ≤ primitiveBound c := by
  cases c
  · exact right_primitive_bound θ
  · exact cross_primitive_bound θ
  · exact left_primitive_bound θ

/-- Ordinary real-frequency Dirichlet tail, with its actual constructed
bounded primitive and the REQUIRED theta-to-nu Jacobian 2pi. -/
theorem coefficient_over_frequency_converges (c : Channel) {a : ℝ} (ha : 0 < a) :
    ∃ l : ℝ, Tendsto (fun B : ℝ => ∫ ν in a..B, coefficient c (2*Real.pi*ν)/ν) atTop (𝓝 l) := by
  apply RWZ.bounded_primitive_integral_converges
    (P:=fun ν => primitive c (2*Real.pi*ν)/(2*Real.pi))
    (C:=primitiveBound c/(2*Real.pi)) ha
  · exact ((primitive_continuous c).comp (continuous_const.mul continuous_id)).div_const _
  · exact (coefficient_continuous c).comp (continuous_const.mul continuous_id)
  · intro ν _
    have hd := ((primitive_derivative c (2*Real.pi*ν)).comp ν
      ((hasDerivAt_id ν).const_mul (2*Real.pi))).div_const (2*Real.pi)
    convert hd using 1
    field_simp [Real.pi_ne_zero]
  · intro ν _
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<2*Real.pi)]
    exact div_le_div_of_nonneg_right (primitive_bound c (2*Real.pi*ν)) (by positivity)

end RWZ.NIAHighFrequency
