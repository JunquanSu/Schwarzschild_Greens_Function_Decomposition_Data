import RWZ.SpectralContourCompletionCornerPrimitive

namespace RWZ.SpectralContourCompletion
open Real Set Filter Metric Complex MeasureTheory
open scoped Topology Interval

noncomputable def cornerArc (σ η R θ : ℝ) : ℂ :=
  (σ*R*Real.cos θ:ℝ)+(η*R*Real.sin θ:ℝ)*I
noncomputable def cornerArcDerivative (σ η R θ : ℝ) : ℂ :=
  (-σ*R*Real.sin θ:ℝ)+(η*R*Real.cos θ:ℝ)*I

theorem corner_arc_derivative (σ η R θ : ℝ) :
    HasDerivAt (cornerArc σ η R) (cornerArcDerivative σ η R θ) θ := by
  have hr := (((Real.hasDerivAt_cos θ).const_mul R).const_mul σ).ofReal_comp
  have hi := ((((Real.hasDerivAt_sin θ).const_mul R).const_mul η).ofReal_comp).mul_const I
  convert hr.add hi using 1
  · funext u
    dsimp only [cornerArc]
    push_cast
    ring
  · dsimp only [cornerArcDerivative]
    push_cast
    ring

theorem corner_arc_mem {σ η R θ : ℝ} (hσ : σ=1 ∨ σ= -1)
    (hη : η=1 ∨ η= -1) (hR : 0≤R) (hθ : θ∈Icc (0:ℝ) (Real.pi/2)) :
    cornerArc σ η R θ∈outerCorner σ η R := by
  have hs : σ^2=1 := by rcases hσ with rfl|rfl <;> norm_num
  have ht : η^2=1 := by rcases hη with rfl|rfl <;> norm_num
  have hθpi : θ≤Real.pi := hθ.2.trans (by linarith [Real.pi_pos])
  have hcos : 0≤Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos,hθ.1],hθ.2⟩
  have hsin : 0≤Real.sin θ := Real.sin_nonneg_of_mem_Icc ⟨hθ.1,hθpi⟩
  have hre : σ*(cornerArc σ η R θ).re=R*Real.cos θ := by
    simp only [cornerArc,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero]
    linear_combination R*Real.cos θ*hs
  have him : η*(cornerArc σ η R θ).im=R*Real.sin θ := by
    simp only [cornerArc,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,I_re,I_im,zero_mul,mul_zero,zero_add,mul_one,add_zero]
    linear_combination R*Real.sin θ*ht
  have hnorm : ‖cornerArc σ η R θ‖=R := by
    have hh := Complex.sq_norm (cornerArc σ η R θ)
    simp only [Complex.normSq_apply,cornerArc,Complex.add_re,Complex.add_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.mul_re,Complex.mul_im,I_re,I_im,zero_mul,mul_zero,mul_one,sub_zero,add_zero,zero_add] at hh
    change ‖cornerArc σ η R θ‖^2=σ*R*Real.cos θ*(σ*R*Real.cos θ)+η*R*Real.sin θ*(η*R*Real.sin θ) at hh
    have hsum := Real.sin_sq_add_cos_sq θ
    have hsum' : (σ*R*Real.cos θ)^2+(η*R*Real.sin θ)^2=R^2 := by
      simp only [mul_pow,hs,ht,one_mul]
      linear_combination R^2*hsum
    nlinarith [norm_nonneg (cornerArc σ η R θ)]
  refine ⟨by rw [hre];exact mul_nonneg hR hcos,
    by rw [hre];exact mul_le_of_le_one_right hR (Real.cos_le_one θ),
    by rw [him];exact mul_nonneg hR hsin,
    by rw [him];exact mul_le_of_le_one_right hR (Real.sin_le_one θ),by rw [hnorm]⟩

theorem corner_vertical_mem {σ η R y : ℝ} (hσ : σ=1 ∨ σ= -1)
    (hη : η=1 ∨ η= -1) (hR : 0≤R) (hy : y∈uIcc 0 (η*R)) :
    ((σ*R:ℝ)+(y:ℂ)*I)∈outerCorner σ η R := by
  have hx : σ*σ=1 := by rcases hσ with rfl|rfl <;> norm_num
  have hY : 0≤η*y ∧ η*y≤R := by
    rcases hη with rfl|rfl
    · simpa only [one_mul,uIcc_of_le hR] using hy
    · rw [neg_one_mul,uIcc_of_ge (by linarith : -R≤0)] at hy
      simp only [neg_one_mul];constructor <;> linarith [hy.1,hy.2]
  have hre : σ*((σ*R:ℝ)+(y:ℂ)*I).re=R := by
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero]
    linear_combination R*hx
  have him : ((σ*R:ℝ)+(y:ℂ)*I).im=y := by simp
  refine ⟨by rw [hre];exact hR,by rw [hre],by rw [him];exact hY.1,by rw [him];exact hY.2,?_⟩
  have hr : R=|((σ*R:ℝ)+(y:ℂ)*I).re| := by
    rcases hσ with rfl|rfl <;> simp [abs_of_nonneg hR]
  exact hr.trans_le (Complex.abs_re_le_norm _)

theorem corner_horizontal_mem {σ η R x : ℝ} (hσ : σ=1 ∨ σ= -1)
    (hη : η=1 ∨ η= -1) (hR : 0≤R) (hx : x∈uIcc (σ*R) 0) :
    ((x:ℂ)+(η*R:ℝ)*I)∈outerCorner σ η R := by
  have hy : η*η=1 := by rcases hη with rfl|rfl <;> norm_num
  have hX : 0≤σ*x ∧ σ*x≤R := by
    rcases hσ with rfl|rfl
    · simpa only [one_mul,uIcc_of_ge hR] using hx
    · rw [neg_one_mul,uIcc_of_le (by linarith : -R≤0)] at hx
      simp only [neg_one_mul];constructor <;> linarith [hx.1,hx.2]
  have him : η*((x:ℂ)+(η*R:ℝ)*I).im=R := by
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,I_re,I_im,zero_mul,mul_zero,mul_one,add_zero,zero_add]
    linear_combination R*hy
  have hre : ((x:ℂ)+(η*R:ℝ)*I).re=x := by simp
  refine ⟨by rw [hre];exact hX.1,by rw [hre];exact hX.2,by rw [him];exact hR,by rw [him],?_⟩
  have hr : R=|((x:ℂ)+(η*R:ℝ)*I).im| := by
    rcases hη with rfl|rfl <;> simp [abs_of_nonneg hR]
  exact hr.trans_le (Complex.abs_im_le_norm _)

end RWZ.SpectralContourCompletion
