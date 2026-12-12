import RWZ.ExteriorInverseCAS
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

namespace RWZ
open Real Set Filter
open scoped Topology

noncomputable def exteriorHeight (y b : ℝ) : ℝ :=
  1+b*Real.cos (y-b)/Real.sin (y-b)+Real.log (b/Real.sin (y-b))

def exteriorHeightInterval (y : ℝ) : Set ℝ := Ioo (max 0 (y-Real.pi)) y

theorem exterior_height_interval {y b : ℝ} (hb : b ∈ exteriorHeightInterval y) :
    0 < b ∧ 0 < y-b ∧ y-b < Real.pi := by
  exact ⟨lt_of_le_of_lt (le_max_left _ _) hb.1,by linarith [hb.2],
    by have hh := lt_of_le_of_lt (le_max_right _ _) hb.1; linarith⟩

theorem exterior_height_derivative (y b : ℝ) (hb : b ∈ exteriorHeightInterval y) :
    HasDerivAt (exteriorHeight y)
      ((b^2+2*b*Real.sin (y-b)*Real.cos (y-b)+(Real.sin (y-b))^2)/
        (b*(Real.sin (y-b))^2)) b := by
  obtain ⟨hb0,hφ0,hφπ⟩ := exterior_height_interval hb
  have hs : 0 < Real.sin (y-b) := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  have hφ := (hasDerivAt_const b y).sub (hasDerivAt_id b)
  have hsin := hφ.sin
  have hcos := hφ.cos
  have hquot := ((hasDerivAt_id b).mul hcos).div hsin hs.ne'
  have hlog := (((hasDerivAt_id b).div hsin hs.ne').log (div_ne_zero hb0.ne' hs.ne'))
  have hd := ((hasDerivAt_const b (1:ℝ)).add hquot).add hlog
  convert hd using 1
  dsimp
  field_simp
  have hh := Real.sin_sq_add_cos_sq (y-b)
  linear_combination -(b^3*(Real.sin (y-b))^4)*hh

theorem exterior_height_derivative_pos {y b : ℝ} (hb : b ∈ exteriorHeightInterval y) :
    0 < deriv (exteriorHeight y) b := by
  obtain ⟨hb0,hφ0,hφπ⟩ := exterior_height_interval hb
  have hs : 0 < Real.sin (y-b) := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  rw [(exterior_height_derivative y b hb).deriv]
  apply div_pos _ (mul_pos hb0 (sq_pos_of_pos hs))
  exact exterior_inverse_height_numerator_pos hs (Real.sin_sq_add_cos_sq (y-b))

theorem exterior_height_strictMono (y : ℝ) : StrictMonoOn (exteriorHeight y) (exteriorHeightInterval y) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro b hb
    exact (exterior_height_derivative y b hb).continuousAt.continuousWithinAt
  · intro b hb
    exact exterior_height_derivative_pos (interior_subset hb)

/-- The singular-looking exceptional left endpoint is genuinely finite:
at y=pi the height tends to ZERO, not negative infinity. -/
theorem exterior_height_pi_left :
    Tendsto (exteriorHeight Real.pi) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hs : Tendsto (fun b : ℝ => Real.sin b/b) (𝓝[≠] 0) (𝓝 1) := by
    have hh := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simpa only [Real.cos_zero,zero_add,Real.sin_zero,sub_zero,smul_eq_mul,
      div_eq_mul_inv,mul_comm] using hh
  have hs' : Tendsto (fun b : ℝ => Real.sin b/b) (𝓝[>] 0) (𝓝 1) :=
    hs.mono_left (nhdsWithin_mono 0 (by intro b hb; simpa using ne_of_gt hb))
  have hr := hs'.inv₀ one_ne_zero
  simp only [inv_div,inv_one] at hr
  have hc : Tendsto Real.cos (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have hh := (Real.continuous_cos.tendsto (0:ℝ)).mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simpa only [Real.cos_zero] using hh
  have hlog := hr.log one_ne_zero
  have hone : Tendsto (fun _ : ℝ => (1:ℝ)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds
  have ht := (hone.sub (hc.mul hr)).add hlog
  norm_num only [mul_one,sub_self,Real.log_one,add_zero] at ht
  convert ht using 1
  ext b
  simp only [exteriorHeight,Real.cos_pi_sub,Real.sin_pi_sub]
  ring

end RWZ
