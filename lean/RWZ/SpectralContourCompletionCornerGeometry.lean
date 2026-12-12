import RWZ.SpectralContourCompletionUpperStar

namespace RWZ.SpectralContourCompletion
open Set Filter Metric Complex
open scoped Topology

noncomputable def cornerAnchor (σ η R : ℝ) : ℂ := (σ*R:ℝ)+I*(η*R:ℝ)
def outerCorner (σ η R : ℝ) : Set ℂ :=
  {z | 0≤σ*z.re ∧ σ*z.re≤R ∧ 0≤η*z.im ∧ η*z.im≤R ∧ R≤‖z‖}

theorem corner_coord {R u a b : ℝ} (hu0 : 0≤u) (huR : u≤R)
    (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    0≤a*R+b*u ∧ u≤a*R+b*u ∧ a*R+b*u≤R := by
  have hR : 0≤R := hu0.trans huR
  have hu := mul_nonneg ha (sub_nonneg.mpr huR)
  have hv := mul_nonneg hb (sub_nonneg.mpr huR)
  constructor
  · exact add_nonneg (mul_nonneg ha hR) (mul_nonneg hb hu0)
  constructor <;> nlinarith

theorem outer_corner_compact {σ η R : ℝ} (hσ : σ=1 ∨ σ= -1)
    (hη : η=1 ∨ η= -1) : IsCompact (outerCorner σ η R) := by
  have hc : IsClosed (outerCorner σ η R) := by
    unfold outerCorner
    exact (isClosed_le continuous_const (continuous_const.mul Complex.continuous_re)).inter
      ((isClosed_le (continuous_const.mul Complex.continuous_re) continuous_const).inter
      ((isClosed_le continuous_const (continuous_const.mul Complex.continuous_im)).inter
      ((isClosed_le (continuous_const.mul Complex.continuous_im) continuous_const).inter
      (isClosed_le continuous_const continuous_norm))))
  apply ((isCompact_Icc (a:= -R) (b:=R)).reProdIm (isCompact_Icc (a:= -R) (b:=R))).of_isClosed_subset hc
  intro z hz
  rcases hz with ⟨hx,hxR,hy,hyR,_⟩
  have hR : 0≤R := hx.trans hxR
  constructor
  · rcases hσ with rfl|rfl <;> simp only [one_mul,neg_one_mul] at hx hxR <;> constructor <;> linarith
  · rcases hη with rfl|rfl <;> simp only [one_mul,neg_one_mul] at hy hyR <;> constructor <;> linarith

/-- Increasing both signed Cartesian coordinates towards the actual
corner cannot cross the inner circle. This is the geometric reason a
single analytic primitive can compare the quarter arc and two edges. -/
theorem outer_corner_star {σ η R : ℝ} (hσ : σ=1 ∨ σ= -1)
    (hη : η=1 ∨ η= -1) : StarConvex ℝ (cornerAnchor σ η R) (outerCorner σ η R) := by
  have hs : σ*σ=1 := by rcases hσ with rfl|rfl <;> norm_num
  have ht : η*η=1 := by rcases hη with rfl|rfl <;> norm_num
  intro y hy a b ha hb hab
  rcases hy with ⟨hx,hxR,hy0,hyR,hyn⟩
  have hre : σ*(a•cornerAnchor σ η R+b•y).re=a*R+b*(σ*y.re) := by
    simp only [cornerAnchor,Complex.add_re,Complex.real_smul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,I_re,I_im,zero_mul,mul_zero,sub_zero]
    linear_combination a*R*hs
  have him : η*(a•cornerAnchor σ η R+b•y).im=a*R+b*(η*y.im) := by
    simp only [cornerAnchor,Complex.add_im,Complex.real_smul,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,I_re,I_im,zero_mul,mul_zero,zero_add]
    linear_combination a*R*ht
  have hxc := corner_coord hx hxR ha hb hab
  have hyc := corner_coord hy0 hyR ha hb hab
  refine ⟨by rw [hre];exact hxc.1,by rw [hre];exact hxc.2.2,
    by rw [him];exact hyc.1,by rw [him];exact hyc.2.2,?_⟩
  have hn : ‖y‖≤‖a•cornerAnchor σ η R+b•y‖ := by
    have hx2 : (σ*y.re)^2≤(σ*(a•cornerAnchor σ η R+b•y).re)^2 := by
      rw [hre];nlinarith [hxc.1,hxc.2.1]
    have hy2 : (η*y.im)^2≤(η*(a•cornerAnchor σ η R+b•y).im)^2 := by
      rw [him];nlinarith [hyc.1,hyc.2.1]
    have hs2 : σ^2=1 := by nlinarith [hs]
    have ht2 : η^2=1 := by nlinarith [ht]
    simp only [mul_pow,hs2,ht2,one_mul] at hx2 hy2
    have hyN := Complex.sq_norm y
    have hzN := Complex.sq_norm (a•cornerAnchor σ η R+b•y)
    simp only [Complex.normSq_apply] at hyN hzN
    nlinarith [norm_nonneg y,norm_nonneg (a•cornerAnchor σ η R+b•y)]
  exact hyn.trans hn

end RWZ.SpectralContourCompletion
