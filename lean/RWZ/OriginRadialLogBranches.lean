import RWZ.OriginRadialLogLocal

namespace RWZ.OriginRadialLog
open Set Filter Complex
open scoped Topology

noncomputable def negativeLog (r : ℂ) : ℂ := Complex.log (-r)
noncomputable def upperLog (r : ℂ) : ℂ := Complex.log r-(Real.pi:ℂ)*Complex.I
noncomputable def lowerLog (r : ℂ) : ℂ := Complex.log r+(Real.pi:ℂ)*Complex.I

theorem negative_log_hasDeriv {r : ℂ} (hr : -r∈Complex.slitPlane) :
    HasDerivAt negativeLog r⁻¹ r := by
  have hd := (Complex.hasDerivAt_log hr).comp r (hasDerivAt_id r).neg
  simpa [negativeLog,Function.comp_def] using hd

theorem upper_log_hasDeriv {r : ℂ} (hr : r∈Complex.slitPlane) : HasDerivAt upperLog r⁻¹ r :=
  (Complex.hasDerivAt_log hr).sub_const ((Real.pi:ℂ)*Complex.I)

theorem lower_log_hasDeriv {r : ℂ} (hr : r∈Complex.slitPlane) : HasDerivAt lowerLog r⁻¹ r :=
  (Complex.hasDerivAt_log hr).add_const ((Real.pi:ℂ)*Complex.I)

theorem negative_log_upper {r : ℂ} (hi : 0<r.im) : negativeLog r=upperLog r := by
  apply Complex.ext
  · simp only [negativeLog,upperLog,Complex.log_re,norm_neg,Complex.sub_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero]
  · simpa only [negativeLog,upperLog,Complex.log_im,Complex.sub_im,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero] using
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos hi

theorem negative_log_lower {r : ℂ} (hi : r.im<0) : negativeLog r=lowerLog r := by
  apply Complex.ext
  · simp only [negativeLog,lowerLog,Complex.log_re,norm_neg,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
  · simpa only [negativeLog,lowerLog,Complex.log_im,Complex.add_im,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero] using
      Complex.arg_neg_eq_arg_add_pi_of_im_neg hi

noncomputable def negativePrimitive (L : ℝ) (ν r : ℂ) : ℂ := logarithmicPrimitive L ν negativeLog r
noncomputable def upperPrimitive (L : ℝ) (ν r : ℂ) : ℂ := logarithmicPrimitive L ν upperLog r
noncomputable def lowerPrimitive (L : ℝ) (ν r : ℂ) : ℂ := logarithmicPrimitive L ν lowerLog r

theorem primitive_upper_overlap (L : ℝ) (ν : ℂ) {r : ℂ} (hi : 0<r.im) :
    negativePrimitive L ν r=upperPrimitive L ν r := by
  unfold negativePrimitive upperPrimitive logarithmicPrimitive
  rw [negative_log_upper hi]

theorem primitive_lower_overlap (L : ℝ) (ν : ℂ) {r : ℂ} (hi : r.im<0) :
    negativePrimitive L ν r=lowerPrimitive L ν r := by
  unfold negativePrimitive lowerPrimitive logarithmicPrimitive
  rw [negative_log_lower hi]

theorem actual_primitive_jump (L : ℝ) (ν r : ℂ) :
    lowerPrimitive L ν r-upperPrimitive L ν r=
      (2*(Real.pi:ℂ)*Complex.I)*miracleJet (regularizer L ν) 4 := by
  unfold lowerPrimitive upperPrimitive logarithmicPrimitive lowerLog upperLog
  ring

theorem actual_branch_primitive_derivatives (L : ℝ) (ν : ℂ) :
    ∃δ : ℝ,0<δ ∧ ∀r : ℂ,‖r‖<δ→
      (-r∈Complex.slitPlane→HasDerivAt (negativePrimitive L ν) (regularizer L ν r/r^5) r) ∧
      (r∈Complex.slitPlane→HasDerivAt (upperPrimitive L ν) (regularizer L ν r/r^5) r ∧
        HasDerivAt (lowerPrimitive L ν) (regularizer L ν r/r^5) r) := by
  obtain ⟨δ,hδ,hlocal⟩ := actual_local_disk L ν
  refine ⟨δ,hδ,fun r hr=>⟨fun hneg=>?_,fun hslit=>⟨?_,?_⟩⟩⟩
  · have h0 : r≠0 := neg_ne_zero.mp (Complex.slitPlane_ne_zero hneg)
    exact logarithmic_primitive_hasDeriv L ν h0 (hlocal r hr).2.2.2.1 (negative_log_hasDeriv hneg)
  · exact logarithmic_primitive_hasDeriv L ν (Complex.slitPlane_ne_zero hslit)
      (hlocal r hr).2.2.2.1 (upper_log_hasDeriv hslit)
  · exact logarithmic_primitive_hasDeriv L ν (Complex.slitPlane_ne_zero hslit)
      (hlocal r hr).2.2.2.1 (lower_log_hasDeriv hslit)

end RWZ.OriginRadialLog
