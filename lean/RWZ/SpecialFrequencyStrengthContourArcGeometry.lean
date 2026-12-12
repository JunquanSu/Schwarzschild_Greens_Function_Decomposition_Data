import RWZ.SpecialFrequencyStrengthContourDensityBound

namespace RWZ
open Set Filter Metric Complex
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1800000

noncomputable def strengthContourRadius (t:ℝ) : ℝ := ‖strengthContourRho 1 t‖
noncomputable def strengthContourAngle (t:ℝ) : ℝ := arg (strengthContourRho 1 t)

theorem strength_contour_angle_range {t:ℝ} (ht:0≤t) :
    0<strengthContourAngle t ∧ strengthContourAngle t<Real.pi := by
  have hi := strength_contour_rho_upper_height ht
  have hn : 0≤arg (strengthContourRho 1 t) := Complex.arg_nonneg_iff.mpr hi.le
  have hne : arg (strengthContourRho 1 t)≠0 := by
    intro hh
    have hz := (Complex.arg_eq_zero_iff.mp hh).2
    linarith
  exact ⟨lt_of_le_of_ne hn (Ne.symm hne),Complex.arg_lt_pi_iff.mpr (Or.inr hi.ne')⟩

theorem strength_contour_radius_large {t:ℝ} (ht:0≤t) : 2<strengthContourRadius t := by
  have hh := (strength_contour_rho_norms (Or.inl rfl) ht).1
  have hB : 8<bankDerivativeHeight := by
    have hb := ExteriorCollar.far_height_large
    dsimp [bankDerivativeHeight]; linarith
  dsimp [strengthContourRadius]
  linarith

theorem strength_contour_circle_upper (t:ℝ) :
    circleMap 0 (strengthContourRadius t) (strengthContourAngle t)=strengthContourRho 1 t := by
  simpa only [circleMap,zero_add,strengthContourRadius,strengthContourAngle] using
    Complex.norm_mul_exp_arg_mul_I (strengthContourRho 1 t)

theorem strength_contour_circle_lower {t:ℝ} (ht:0≤t) :
    circleMap 0 (strengthContourRadius t) (2*Real.pi-strengthContourAngle t)=strengthContourRho (-1) t := by
  have hp := periodic_circleMap (0:ℂ) (strengthContourRadius t) (-strengthContourAngle t)
  rw [show -strengthContourAngle t+2*Real.pi=2*Real.pi-strengthContourAngle t by ring] at hp
  rw [hp,strength_contour_rho_conj (Or.inl rfl) ht,←strength_contour_circle_upper t]
  simp only [circleMap,zero_add,map_mul,Complex.conj_ofReal,Complex.ofReal_neg]
  rw [←Complex.exp_conj]
  simp

theorem strength_contour_circle_slit {R θ:ℝ} (hR:2<R) (hθ:θ∈Ioo (-Real.pi) Real.pi) :
    circleMap 0 R θ∈strengthContourSlit := by
  change 0<(circleMap 0 R θ-1).re ∨ (circleMap 0 R θ-1).im≠0
  by_cases hθ0:θ=0
  · subst θ
    left
    simp [circleMap]
    linarith
  · right
    have hs : Real.sin θ≠0 := (Real.sin_eq_zero_iff_of_lt_of_lt hθ.1 hθ.2).not.mpr hθ0
    have hh : (circleMap 0 R θ-1).im=R*Real.sin θ := by
      simp [circleMap,Complex.exp_mul_I,←Complex.ofReal_sin,←Complex.ofReal_cos]
    rw [hh]
    exact mul_ne_zero (by linarith) hs

theorem strength_contour_cos_left {θ u:ℝ} (hθ:0≤θ) (hθπ:θ≤Real.pi)
    (hu:u∈Icc θ (2*Real.pi-θ)) : Real.cos u≤Real.cos θ := by
  by_cases hp:u≤Real.pi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hθ hp hu.1
  · have hh := Real.cos_le_cos_of_nonneg_of_le_pi hθ
      (show 2*Real.pi-u≤Real.pi by linarith) (show θ≤2*Real.pi-u by linarith [hu.2])
    simpa only [Real.cos_two_pi_sub] using hh

/-- The ACTUAL closing circular arc is wholly to the left of its
physical radial endpoints. Its smallness is derived below; no contour
deformation or winding number is taken as a premise. -/
theorem strength_contour_left_arc_re {t u:ℝ} (ht:0≤t)
    (hu:u∈Icc (strengthContourAngle t) (2*Real.pi-strengthContourAngle t)) :
    (circleMap 0 (strengthContourRadius t) u).re≤1-t/8 := by
  have hθ := strength_contour_angle_range ht
  have hc := strength_contour_cos_left hθ.1.le hθ.2.le hu
  have hm := mul_le_mul_of_nonneg_left hc (show 0≤strengthContourRadius t by dsimp [strengthContourRadius]; positivity)
  have he := congrArg Complex.re (strength_contour_circle_upper t)
  simp only [circleMap,Complex.add_re,Complex.zero_re,zero_add] at he
  have hx (v:ℝ) : ((strengthContourRadius t:ℂ)*Complex.exp (v*Complex.I)).re=
      strengthContourRadius t*Real.cos v := by
    simp [Complex.exp_mul_I,←Complex.ofReal_sin,←Complex.ofReal_cos]
  rw [hx] at he
  have hb := (strength_contour_rho_coordinates (Or.inl rfl) ht).2
  rw [circleMap,zero_add]
  rw [hx]
  linarith

end RWZ
