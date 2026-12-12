import RWZ.ExteriorInversePolar

namespace RWZ
open Real Complex Set Filter
open scoped Topology

theorem exterior_tortoise_im (ρ : ℂ) :
    (exteriorComplexTortoise ρ).im = ρ.im+Complex.arg (ρ-1) := by
  simp only [exteriorComplexTortoise,Complex.add_im,Complex.log_im]

theorem exterior_tortoise_re (ρ : ℂ) :
    (exteriorComplexTortoise ρ).re = ρ.re+Real.log ‖ρ-1‖ := by
  simp only [exteriorComplexTortoise,Complex.add_re,Complex.log_re]

theorem exterior_tortoise_im_zero {ρ : ℂ} (he : (exteriorComplexTortoise ρ).im = 0) : ρ.im = 0 := by
  rw [exterior_tortoise_im] at he
  by_contra h
  rcases lt_or_gt_of_ne h with hn|hp
  · have ha : Complex.arg (ρ-1) < 0 := Complex.arg_neg_iff.mpr (by simpa using hn)
    linarith
  · have ha : 0 ≤ Complex.arg (ρ-1) := Complex.arg_nonneg_iff.mpr (by simpa using hp.le)
    linarith

theorem exterior_tortoise_positive_im {ρ : ℂ} (hslit : ρ-1 ∈ Complex.slitPlane)
    (he : 0 < (exteriorComplexTortoise ρ).im) : 0 < ρ.im := by
  rw [exterior_tortoise_im] at he
  by_contra h
  rcases lt_or_eq_of_le (not_lt.mp h) with hn|hz
  · have ha : Complex.arg (ρ-1) < 0 := Complex.arg_neg_iff.mpr (by simpa using hn)
    linarith
  · have hwim : (ρ-1).im = 0 := by simpa using hz
    have hwre : 0 < (ρ-1).re := hslit.resolve_right (by intro hn; exact hn hwim)
    have ha := Complex.arg_eq_zero_iff.mpr ⟨hwre.le,hwim⟩
    rw [ha,hz] at he
    linarith

theorem exterior_upper_coordinates {ρ : ℂ} {h y : ℝ} (hy : 0 < y)
    (hslit : ρ-1 ∈ Complex.slitPlane)
    (he : exteriorComplexTortoise ρ = (h:ℂ)+(y:ℂ)*Complex.I) :
    ρ.im ∈ exteriorHeightInterval y ∧ exteriorHeight y ρ.im = h ∧
      ρ = exteriorPolarRho ρ.im (y-ρ.im) := by
  have him : ρ.im+Complex.arg (ρ-1) = y := by
    have hh := congrArg Complex.im he
    simpa only [exterior_tortoise_im,Complex.add_im,Complex.ofReal_im,Complex.mul_im,
      Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,zero_add,add_zero] using hh
  have hre : ρ.re+Real.log ‖ρ-1‖ = h := by
    have hh := congrArg Complex.re he
    simpa only [exterior_tortoise_re,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero] using hh
  have hb : 0 < ρ.im := exterior_tortoise_positive_im hslit (by rw [he]; simpa using hy)
  have hn : 0 < ‖ρ-1‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hslit)
  have hφnonneg : 0 ≤ Complex.arg (ρ-1) := Complex.arg_nonneg_iff.mpr (by simpa using hb.le)
  have hφne : Complex.arg (ρ-1) ≠ 0 := by
    intro hz
    have hh := (Complex.arg_eq_zero_iff.mp hz).2
    simp only [Complex.sub_im,Complex.one_im,sub_zero] at hh
    linarith
  have hφ0 : 0 < Complex.arg (ρ-1) := lt_of_le_of_ne hφnonneg (Ne.symm hφne)
  have hφπ : Complex.arg (ρ-1) < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hslit)
  have hφ : y-ρ.im = Complex.arg (ρ-1) := by linarith
  have hs : 0 < Real.sin (Complex.arg (ρ-1)) := Real.sin_pos_of_pos_of_lt_pi hφ0 hφπ
  have hsin : Real.sin (Complex.arg (ρ-1)) = ρ.im/‖ρ-1‖ := by simpa using Complex.sin_arg (ρ-1)
  have hcos : Real.cos (Complex.arg (ρ-1)) = (ρ.re-1)/‖ρ-1‖ := by
    simpa using Complex.cos_arg (Complex.slitPlane_ne_zero hslit)
  have ha : ρ.im*Real.cos (Complex.arg (ρ-1))/Real.sin (Complex.arg (ρ-1)) = ρ.re-1 := by
    rw [hsin,hcos]
    field_simp
  have hr : ρ.im/Real.sin (Complex.arg (ρ-1)) = ‖ρ-1‖ := by
    rw [hsin]
    field_simp
  have hbi : ρ.im ∈ exteriorHeightInterval y := by
    constructor
    · exact max_lt hb (by linarith)
    · linarith
  refine ⟨hbi,?_,?_⟩
  · unfold exteriorHeight
    rw [hφ,ha,hr]
    linarith
  · rw [hφ]
    apply Complex.ext
    · simp only [exteriorPolarRho,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
        Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
      linarith
    · simp only [exterior_polar_im]

theorem exterior_upper_unique {ρ : ℂ} {h y : ℝ} (hh : 0 < h) (hy : 0 < y)
    (hslit : ρ-1 ∈ Complex.slitPlane)
    (he : exteriorComplexTortoise ρ = (h:ℂ)+(y:ℂ)*Complex.I) : ρ = exteriorUpperRho h y := by
  obtain ⟨hbi,hheight,hρ⟩ := exterior_upper_coordinates hy hslit he
  have hr := exterior_height_root h y hh hy
  have hb := (exterior_height_strictMono y).injOn hbi hr.1 (hheight.trans hr.2.symm)
  rw [hρ,hb]
  rfl

end RWZ
