import RWZ.GeneralASStokesContourParameters

namespace RWZ
open Set Filter Metric
open scoped Topology

/-- A genuine convex open tube about each actual tilted far ray. It
remains on the existing inverse's nonperiodic physical branch. -/
def gascTube (σ:ℝ) : Set ℂ := {X | ExteriorCollar.farHeight<σ*X.im ∧
  0<X.re+σ*X.im/2 ∧ 0<σ*X.im/2-X.re}

theorem gasc_tube_open (σ:ℝ) : IsOpen (gascTube σ) := by
  exact (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)).inter
    ((isOpen_lt continuous_const (Complex.continuous_re.add
      ((continuous_const.mul Complex.continuous_im).div_const 2))).inter
      (isOpen_lt continuous_const (((continuous_const.mul Complex.continuous_im).div_const 2).sub
        Complex.continuous_re)))

theorem gasc_tube_convex (σ:ℝ) : Convex ℝ (gascTube σ) := by
  have h0 := (convex_Ioi (𝕜:=ℝ) ExteriorCollar.farHeight).linear_preimage
    ((σ • Complex.imCLM).toLinearMap)
  have h1 := (convex_Ioi (𝕜:=ℝ) (0:ℝ)).linear_preimage
    ((Complex.reCLM+(σ/2) • Complex.imCLM).toLinearMap)
  have h2 := (convex_Ioi (𝕜:=ℝ) (0:ℝ)).linear_preimage
    (((σ/2) • Complex.imCLM-Complex.reCLM).toLinearMap)
  convert h0.inter (h1.inter h2) using 1
  ext X
  simp only [gascTube,mem_setOf_eq,mem_inter_iff,mem_preimage,mem_Ioi,
    ContinuousLinearMap.coe_coe,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply,Complex.reCLM_apply,Complex.imCLM_apply,smul_eq_mul]
  simp only [div_mul_eq_mul_div]

theorem gasc_tube_domain {σ:ℝ} (hσ:σ=1 ∨ σ=-1) {X:ℂ} (hX:X∈gascTube σ) :
    X∈exteriorAnalyticDomain := by
  right
  apply ExteriorCollar.far_height_cone
  · have hh := ExteriorCollar.far_height_large
    rcases hσ with rfl|rfl
    · rw [abs_of_pos (by dsimp [gascTube] at hX; linarith : 0<X.im)]
      simpa only [one_mul] using hX.1.le
    · rw [abs_of_neg (by dsimp [gascTube] at hX; linarith : X.im<0)]
      simpa using hX.1.le
  · dsimp [gascTube] at hX
    rcases hσ with rfl|rfl <;> simp only [one_mul,neg_mul,one_mul] at hX
    · rw [abs_of_pos (by linarith [ExteriorCollar.far_height_large] : 0<X.im)]
      exact abs_le.mpr ⟨by linarith [hX.2.1],by linarith [hX.2.2]⟩
    · rw [abs_of_neg (by linarith [ExteriorCollar.far_height_large] : X.im<0)]
      exact abs_le.mpr ⟨by linarith [hX.2.1],by linarith [hX.2.2]⟩

theorem gasc_point_tube {σ t:ℝ} (hσ:σ=1 ∨ σ=-1) (ht:0≤t) :
    strengthContourPoint σ t∈gascTube σ := by
  have hB := ExteriorCollar.far_height_large
  dsimp [gascTube,strengthContourPoint,ExteriorCollar.point,ExteriorCollar.base,
    ExteriorCollar.speed,bankDerivativeHeight,bankDerivativeTilt]
  rcases hσ with rfl|rfl <;>
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,zero_sub,
      add_zero,zero_add,mul_one,one_mul,neg_mul,neg_neg] <;> constructor
  all_goals first | linarith | constructor <;> linarith

/-- Analytic continuation on this actual convex tube from its open
intersection with the right half-plane. Equality is not an input on the
negative-real portion of the ray. -/
theorem gasc_tube_identity {σ:ℝ} (hσ:σ=1 ∨ σ=-1) {f g:ℂ→ℂ}
    (hf:AnalyticOnNhd ℂ f (gascTube σ)) (hg:AnalyticOnNhd ℂ g (gascTube σ))
    (hr:∀X:ℂ,0<X.re → f X=g X) {X:ℂ} (hX:X∈gascTube σ) : f X=g X := by
  let z := strengthContourPoint σ 0
  have hz : z∈gascTube σ := gasc_point_tube hσ (by norm_num)
  have hzr : 0<z.re := by simp [z,strengthContourPoint,ExteriorCollar.point,ExteriorCollar.base]
  have he : f=ᶠ[𝓝[≠] z] g := by
    filter_upwards [nhdsWithin_le_nhds (exterior_right_halfplane_open.mem_nhds hzr)] with Y hY
    exact hr Y hY
  exact hf.eqOn_of_preconnected_of_frequently_eq hg (gasc_tube_convex σ).isPreconnected hz he.frequently hX

end RWZ
