import RWZ.SpectralContourRefinementRightMixedGlobalOrdinary
import RWZ.SpecialFrequencyStrengthContourPrimitive
import Mathlib.Analysis.Complex.Convex

namespace RWZ.SpectralContourRefinement.RightOriginShape
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

/-- The compact branch quadrant stays a genuine distance from zero. -/
def closedQuarter (σ η ε : ℝ) : Set ℂ := {z|
  0≤σ*z.re ∧ σ*z.re≤ε ∧ 0≤η*z.im ∧ η*z.im≤ε ∧ ε/2≤σ*z.re+η*z.im}

def openQuarter (σ η : ℝ) : Set ℂ := {z|0<σ*z.re ∧ 0<η*z.im}

noncomputable def anchor (σ η ε : ℝ) : ℂ := point σ ε (η*ε)
noncomputable def curve (σ η ε θ : ℝ) : ℂ := point σ (ε*Real.cos θ) (η*(ε*Real.sin θ))
noncomputable def tangent (σ η ε θ : ℝ) : ℂ :=
  (σ*(-ε*Real.sin θ):ℝ)+(η*(ε*Real.cos θ):ℝ)*I

theorem openQuarter_open (σ η : ℝ) : IsOpen (openQuarter σ η) := by
  have hr : Continuous (fun z : ℂ=>σ*z.re) := by fun_prop
  have hi : Continuous (fun z : ℂ=>η*z.im) := by fun_prop
  exact (isOpen_lt (continuous_const (y:=(0:ℝ))) hr).inter
    (isOpen_lt (continuous_const (y:=(0:ℝ))) hi)

theorem openQuarter_convex (σ η : ℝ) (hσ : σ=1 ∨ σ= -1) (hη : η=1 ∨ η= -1) :
    Convex ℝ (openQuarter σ η) := by
  rcases hσ with rfl|rfl <;> rcases hη with rfl|rfl
  · simpa [openQuarter] using (convex_halfSpace_re_gt (0:ℝ)).inter (convex_halfSpace_im_gt (0:ℝ))
  · simpa [openQuarter] using (convex_halfSpace_re_gt (0:ℝ)).inter (convex_halfSpace_im_lt (0:ℝ))
  · simpa [openQuarter] using (convex_halfSpace_re_lt (0:ℝ)).inter (convex_halfSpace_im_gt (0:ℝ))
  · simpa [openQuarter] using (convex_halfSpace_re_lt (0:ℝ)).inter (convex_halfSpace_im_lt (0:ℝ))

theorem closedQuarter_closed (σ η ε : ℝ) : IsClosed (closedQuarter σ η ε) := by
  have hr : Continuous (fun z : ℂ=>σ*z.re) := by fun_prop
  have hi : Continuous (fun z : ℂ=>η*z.im) := by fun_prop
  exact (isClosed_le (continuous_const (y:=(0:ℝ))) hr).inter
    ((isClosed_le hr (continuous_const (y:=ε))).inter
    ((isClosed_le (continuous_const (y:=(0:ℝ))) hi).inter
    ((isClosed_le hi (continuous_const (y:=ε))).inter
      (isClosed_le (continuous_const (y:=ε/2)) (hr.add hi)))))

theorem closedQuarter_convex (σ η ε : ℝ) : Convex ℝ (closedQuarter σ η ε) := by
  intro z hz w hw a b ha hb hab
  rcases hz with ⟨hz0,hz1,hz2,hz3,hz4⟩
  rcases hw with ⟨hw0,hw1,hw2,hw3,hw4⟩
  simp only [closedQuarter,mem_setOf_eq,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  change 0≤σ*(a*z.re+b*w.re) ∧ σ*(a*z.re+b*w.re)≤ε ∧
    0≤η*(a*z.im+b*w.im) ∧ η*(a*z.im+b*w.im)≤ε ∧
      ε/2≤σ*(a*z.re+b*w.re)+η*(a*z.im+b*w.im)
  refine ⟨?_,?_,?_,?_,?_⟩
  · nlinarith [mul_nonneg ha hz0,mul_nonneg hb hw0]
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr hz1),mul_nonneg hb (sub_nonneg.mpr hw1)]
  · nlinarith [mul_nonneg ha hz2,mul_nonneg hb hw2]
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr hz3),mul_nonneg hb (sub_nonneg.mpr hw3)]
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr hz4),mul_nonneg hb (sub_nonneg.mpr hw4)]

theorem closedQuarter_nonzero {σ η ε : ℝ} (hε : 0<ε) {z : ℂ}
    (hz : z∈closedQuarter σ η ε) : z≠0 := by
  intro he
  rw [he] at hz
  have h:=hz.2.2.2.2
  simp only [Complex.zero_re,Complex.zero_im,mul_zero,add_zero] at h
  linarith

theorem closedQuarter_compact {σ η ε : ℝ} (hσ : σ=1 ∨ σ= -1) (hη : η=1 ∨ η= -1) :
    IsCompact (closedQuarter σ η ε) := by
  apply (isCompact_closedBall (0:ℂ) (2*ε)).of_isClosed_subset (closedQuarter_closed σ η ε)
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  have hr : |z.re|≤ε := by rcases hσ with rfl|rfl <;> simp only [closedQuarter,mem_setOf_eq,one_mul,neg_one_mul] at hz <;> rcases hz with ⟨h0,h1,_⟩ <;> rw [abs_le] <;> constructor <;> linarith
  have hi : |z.im|≤ε := by rcases hη with rfl|rfl <;> simp only [closedQuarter,mem_setOf_eq,one_mul,neg_one_mul] at hz <;> rcases hz with ⟨_,_,h0,h1,_⟩ <;> rw [abs_le] <;> constructor <;> linarith
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)

theorem anchor_mem {σ η ε : ℝ} (hσ : σ=1 ∨ σ= -1) (hη : η=1 ∨ η= -1) (hε : 0<ε) :
    anchor σ η ε∈closedQuarter σ η ε ∧ anchor σ η ε∈openQuarter σ η := by
  rcases hσ with rfl|rfl <;> rcases hη with rfl|rfl <;>
    simp [anchor,point,closedQuarter,openQuarter,hε.le,hε] <;> linarith

theorem curve_closed {σ η ε θ : ℝ} (hσ : σ=1 ∨ σ= -1) (hη : η=1 ∨ η= -1)
    (hε : 0<ε) (hθ : θ∈Icc 0 (Real.pi/2)) : curve σ η ε θ∈closedQuarter σ η ε := by
  have hs := Real.sin_nonneg_of_mem_Icc (show θ∈Icc 0 Real.pi from ⟨hθ.1,by linarith [hθ.2,Real.pi_pos]⟩)
  have hc := Real.cos_nonneg_of_mem_Icc (show θ∈Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩)
  have hsum : (1:ℝ)/2≤Real.cos θ+Real.sin θ := by
    nlinarith [Real.sin_sq_add_cos_sq θ,mul_nonneg hs hc]
  have hp := mul_le_mul_of_nonneg_left hsum hε.le
  rcases hσ with rfl|rfl <;> rcases hη with rfl|rfl <;>
    simp only [curve,point,closedQuarter,mem_setOf_eq,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      mul_zero,zero_mul,sub_zero,zero_sub,mul_one,one_mul,zero_add,add_zero,neg_one_mul,neg_neg]
      <;> exact ⟨mul_nonneg hε.le hc,mul_le_of_le_one_right hε.le (Real.cos_le_one _),
        mul_nonneg hε.le hs,mul_le_of_le_one_right hε.le (Real.sin_le_one _),by nlinarith⟩

theorem curve_open {σ η ε θ : ℝ} (hσ : σ=1 ∨ σ= -1) (hη : η=1 ∨ η= -1)
    (hε : 0<ε) (hθ : θ∈Ioo 0 (Real.pi/2)) : curve σ η ε θ∈openQuarter σ η := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,Real.pi_pos])
  have hc := Real.cos_pos_of_mem_Ioo (show θ∈Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [hθ.1,Real.pi_pos],hθ.2⟩)
  rcases hσ with rfl|rfl <;> rcases hη with rfl|rfl <;>
    simpa [curve,point,openQuarter] using And.intro (mul_pos hε hc) (mul_pos hε hs)

theorem curve_derivative (σ η ε θ : ℝ) : HasDerivAt (curve σ η ε) (tangent σ η ε θ) θ := by
  have hr := (((Real.hasDerivAt_cos θ).const_mul ε).const_mul σ).ofReal_comp
  have hi := ((((Real.hasDerivAt_sin θ).const_mul ε).const_mul η).ofReal_comp).mul_const I
  convert hr.add hi using 1
  simp only [curve,point,tangent]
  push_cast
  ring

end RWZ.SpectralContourRefinement.RightOriginShape
