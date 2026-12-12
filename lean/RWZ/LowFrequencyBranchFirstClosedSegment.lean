import RWZ.LowFrequencyBranchFirstClosedGerm

namespace RWZ.LowFrequencyBranchFirst.FreePath
open Set Filter MeasureTheory
open scoped Topology

/-- A chord from |w| to w stays in RHP and outside the half-radius
disk. This uniform geometry includes points arbitrarily near either
imaginary boundary; it uses no exponential decay there. -/
theorem actual_radial_segment_geometry {w z : ℂ} (hw : 0<w.re)
    (hz : z∈segment ℝ (‖w‖:ℂ) w) :
    0<z.re ∧ ‖w‖/2≤‖z‖ ∧ ‖z‖≤‖w‖ := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hz
  have hr : 0<‖w‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (Or.inl hw))
  have hre : (a • (‖w‖:ℂ)+b • w).re=a*‖w‖+b*w.re := by simp
  have him : (a • (‖w‖:ℂ)+b • w).im=b*w.im := by simp
  have hpos : 0<a*‖w‖+b*w.re := by
    by_cases hz : a=0
    · have hbone : b=1 := by simpa only [hz,zero_add] using hab
      simp only [hz,hbone,zero_mul,one_mul,zero_add]
      exact hw
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm hz)) hr) (mul_nonneg hb hw.le)
  have hwsq : w.re^2+w.im^2=‖w‖^2 := by rw [Complex.sq_norm,Complex.normSq_apply];ring
  have hs : (a^2+b^2)*‖w‖^2≤‖a • (‖w‖:ℂ)+b • w‖^2 := by
    rw [Complex.sq_norm (a • (‖w‖:ℂ)+b • w),Complex.normSq_apply,hre,him]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg ha hb) hr.le) hw.le]
  have hhalf : ‖w‖/2≤‖a • (‖w‖:ℂ)+b • w‖ := by
    have habs : (1/2:ℝ)≤a^2+b^2 := by nlinarith [sq_nonneg (a-b)]
    nlinarith [mul_le_mul_of_nonneg_right habs (sq_nonneg ‖w‖),norm_nonneg (a • (‖w‖:ℂ)+b • w)]
  refine ⟨by rw [hre];exact hpos,hhalf,?_⟩
  calc
    _ ≤ ‖a • (‖w‖:ℂ)‖+‖b • w‖ := norm_add_le _ _
    _ = (a+b)*‖w‖ := by
      simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg w)]
      ring
    _ = _ := by rw [hab,one_mul]

/-- The SAME constructed closed-forcing primitive approaches its real
radial value uniformly throughout RHP at infinity. -/
theorem actual_closed_primitive_radial_comparison (ell : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ w : ℂ,0<w.re → 2≤‖w‖ →
      ‖closedPrimitive ell w-closedPrimitive ell (‖w‖:ℂ)‖≤C/‖w‖^2 := by
  obtain ⟨C,hC,hbound⟩ := actual_closed_forcing_exterior_bound ell
  refine ⟨16*C,by positivity,fun w hw hnorm => ?_⟩
  have hr : 0<‖w‖ := lt_of_lt_of_le (by norm_num) hnorm
  have hb (z : ℂ) (hz : z∈segment ℝ (‖w‖:ℂ) w) :
      ‖SphericalVolterraPrimitive.forcing ell z‖≤8*C/‖w‖^3 := by
    obtain ⟨hzr,hzlo,_hzhi⟩ := actual_radial_segment_geometry hw hz
    calc
      _ ≤ C/‖z‖^3 := hbound z hzr.le (by linarith)
      _ ≤ C/(‖w‖/2)^3 := div_le_div_of_nonneg_left hC.le (by positivity)
        (pow_le_pow_left₀ (by positivity) hzlo 3)
      _ = _ := by field_simp;ring
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (actual_closed_primitive_derivative ell (actual_radial_segment_geometry hw hz).1).hasDerivWithinAt)
    hb (convex_segment (‖w‖:ℂ) w) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have hdist : ‖w-(‖w‖:ℂ)‖≤2*‖w‖ := by
    have hh := norm_sub_le w (‖w‖:ℂ)
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg w),two_mul] using hh
  calc
    _ ≤ (8*C/‖w‖^3)*‖w-(‖w‖:ℂ)‖ := h
    _ ≤ (8*C/‖w‖^3)*(2*‖w‖) := mul_le_mul_of_nonneg_left hdist (by positivity)
    _ = _ := by field_simp;ring

end RWZ.LowFrequencyBranchFirst.FreePath
