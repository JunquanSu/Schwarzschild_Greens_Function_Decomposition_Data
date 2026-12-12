import RWZ.QNMFirstCorrectionPassive
import Mathlib.Analysis.Complex.CauchyIntegral

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology

theorem passive_rectangle_identity (square : Bool) {T : ℝ} (hT : 1≤T) :
    I*(∫y in (-T)..T,passiveKernel square (1+(y:ℂ)*I))=
      (∫x : ℝ in (1:ℝ)..T,passiveKernel square ((x:ℂ)+(-T:ℂ)*I))-
      (∫x : ℝ in (1:ℝ)..T,passiveKernel square ((x:ℂ)+(T:ℂ)*I))+
      I*(∫y in (-T)..T,passiveKernel square ((T:ℂ)+(y:ℂ)*I)) := by
  have hTp : 0<T := zero_lt_one.trans_le hT
  have hd : DifferentiableOn ℂ (passiveKernel square) ((uIcc (1:ℝ) T) ×ℂ (uIcc (-T) T)) := by
    intro z hz
    have hr : z.re∈Icc (1:ℝ) T := by simpa only [uIcc_of_le hT] using hz.1
    exact (passive_differentiable square (zero_lt_one.trans_le hr.1)).differentiableWithinAt
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (passiveKernel square) (⟨1,-T⟩:ℂ) (⟨T,T⟩:ℂ) hd
  simp only [Complex.ofReal_one,Complex.ofReal_neg,smul_eq_mul] at he
  linear_combination -he

theorem passive_at_height (square : Bool) {T : ℝ} {z : ℂ} (hT : 1≤T)
    (hz : z.im≠0) (hx : 0≤z.re) (hn : T≤‖z‖) :
    ‖passiveKernel square z‖≤2*unitBound^2/(T*sqrt T) :=
  (passive_bound square hz hx (hT.trans hn)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul hn (sqrt_le_sqrt hn) (sqrt_nonneg _) (norm_nonneg _)))

theorem passive_horizontal_bound (square upper : Bool) {T : ℝ} (hT : 1≤T) :
    ‖∫x : ℝ in (1:ℝ)..T,passiveKernel square ((x:ℂ)+(if upper then (T:ℂ) else (-T:ℂ))*I)‖≤
      2*unitBound^2/sqrt T := by
  have hTp : 0<T := zero_lt_one.trans_le hT
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=1) (b:=T) (C:=2*unitBound^2/(T*sqrt T))
    (f:=fun x : ℝ=>passiveKernel square ((x:ℂ)+(if upper then (T:ℂ) else (-T:ℂ))*I)) (by
      intro x hx
      have hx' : x∈Ioc (1:ℝ) T := by simpa only [uIoc_of_le hT] using hx
      let z : ℂ := (x:ℂ)+(if upper then (T:ℂ) else (-T:ℂ))*I
      have hr : z.re=x := by cases upper <;> simp [z]
      have hi : |z.im|=T := by cases upper <;> simp [z,abs_of_pos hTp]
      have hn : z.im≠0 := by intro he;rw [he,abs_zero] at hi;linarith
      exact passive_at_height square hT hn (by rw [hr];linarith only [hx'.1])
        (hi.symm.trans_le (Complex.abs_im_le_norm z)))
  rw [abs_of_nonneg (by linarith only [hT] : 0≤T-1)] at hh
  calc
    _≤(2*unitBound^2/(T*sqrt T))*(T-1) := hh
    _≤(2*unitBound^2/(T*sqrt T))*T := by gcongr;linarith
    _=2*unitBound^2/sqrt T := by field_simp;ring

theorem passive_right_bound (square : Bool) {T : ℝ} (hT : 1≤T) :
    ‖∫y in (-T)..T,passiveKernel square ((T:ℂ)+(y:ℂ)*I)‖≤4*unitBound^2/sqrt T := by
  have hTp : 0<T := zero_lt_one.trans_le hT
  have hae : ∀ᵐ y : ℝ,y≠0 := by simp [ae_iff]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (a:=-T) (b:=T) (C:=2*unitBound^2/(T*sqrt T))
    (f:=fun y : ℝ=>passiveKernel square ((T:ℂ)+(y:ℂ)*I)) (by
      filter_upwards [hae] with y hy
      intro _
      have hz : ((T:ℂ)+(y:ℂ)*I).im≠0 := by simpa using hy
      have hr : ((T:ℂ)+(y:ℂ)*I).re=T := by simp
      exact passive_at_height square hT hz (by rw [hr];exact hTp.le)
        ((by rw [hr,abs_of_pos hTp] : T=|((T:ℂ)+(y:ℂ)*I).re|).trans_le
          (Complex.abs_re_le_norm _)))
  have ha : |T-(-T)|=2*T := by rw [abs_of_pos (by linarith only [hTp])];ring
  rw [ha] at hh
  exact hh.trans_eq (by field_simp;ring)

/-- All three zero entries have a quantitative finite contour closure.
No unproved vanishing arc or infinite integral identity is supplied. -/
theorem passive_vertical_bound (square : Bool) {T : ℝ} (hT : 1≤T) :
    ‖I*(∫y in (-T)..T,passiveKernel square (1+(y:ℂ)*I))‖≤8*unitBound^2/sqrt T := by
  rw [passive_rectangle_identity square hT]
  have hmul : ‖I*(∫y in (-T)..T,passiveKernel square ((T:ℂ)+(y:ℂ)*I))‖≤4*unitBound^2/sqrt T := by
    simpa only [norm_mul,norm_I,one_mul] using passive_right_bound square hT
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add (passive_horizontal_bound square false hT)
      (passive_horizontal_bound square true hT))) hmul).trans_eq (by ring))

end RWZ.QNMFirstCorrection
