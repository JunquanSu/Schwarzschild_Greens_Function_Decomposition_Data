import RWZ.LowFrequencyBranchFirstSpatialForcingLogTail

namespace RWZ.LowFrequencyBranchFirst.SpatialForcing
open Set Filter
open scoped Topology

/-- Actual primitive comparison uniform over the complete spatial RHP
exterior. The norm-safe chord controls approach to both imaginary sides;
no bankwise infinity constant or contour identity is a premise. -/
theorem actual_regular_primitive_radial_comparison (ell : ℕ) (hell : 2≤ell) (a : ℂ) :
    ∃ R C : ℝ,0<R ∧ 0<C ∧ ∀ w : ℂ,0<w.re → R≤‖w‖ →
      ‖regularForcingPrimitive ell a w-regularForcingPrimitive ell a (‖w‖:ℂ)‖≤
        C*(Real.log (3*‖w‖)+Real.pi+1)^2/‖w‖ := by
  obtain ⟨R0,C,hR0,hC,hbound⟩ := actual_regular_forcing_coordinate_bound ell hell a
  refine ⟨2*R0,8*C,by positivity,by positivity,fun w hw hnorm => ?_⟩
  have hr : 0<‖w‖ := (by linarith : (0:ℝ)<2*R0).trans_le hnorm
  have hb (z : ℂ) (hz : z∈segment ℝ (‖w‖:ℂ) w) :
      ‖regularForcing ell a z‖≤4*C*(Real.log (3*‖w‖)+Real.pi+1)^2/‖w‖^2 := by
    obtain ⟨hzr,hzlo,hzhi⟩ := FreePath.actual_radial_segment_geometry hw hz
    have hcut : R0≤‖z‖ := by linarith
    have hzp : 0<‖z‖ := (by linarith : (0:ℝ)<R0).trans_le hcut
    have hlog := Real.log_le_log (by positivity : (0:ℝ)<3*‖z‖) (mul_le_mul_of_nonneg_left hzhi (by norm_num : (0:ℝ)≤3))
    have hnum : (Real.log (3*‖z‖)+Real.pi+1)^2≤(Real.log (3*‖w‖)+Real.pi+1)^2 := by
      have hlog0 : 0≤Real.log (3*‖z‖) := Real.log_nonneg (by linarith)
      exact (sq_le_sq₀ (by positivity) (by linarith [Real.pi_pos])).mpr (by linarith)
    calc
      _ ≤ C*(Real.log (3*‖z‖)+Real.pi+1)^2/‖z‖^2 := hbound z hzr hcut
      _ ≤ C*(Real.log (3*‖w‖)+Real.pi+1)^2/(‖w‖/2)^2 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum hC.le) (by positivity)
          (pow_le_pow_left₀ (by positivity) hzlo 2)
      _ = _ := by field_simp;ring
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (actual_regular_forcing_primitive_derivative ell hell a
      (FreePath.actual_radial_segment_geometry hw hz).1).hasDerivWithinAt)
    hb (convex_segment (‖w‖:ℂ) w) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have hdist : ‖w-(‖w‖:ℂ)‖≤2*‖w‖ := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg w),two_mul] using
      norm_sub_le w (‖w‖:ℂ)
  calc
    _ ≤ (4*C*(Real.log (3*‖w‖)+Real.pi+1)^2/‖w‖^2)*‖w-(‖w‖:ℂ)‖ := hh
    _ ≤ (4*C*(Real.log (3*‖w‖)+Real.pi+1)^2/‖w‖^2)*(2*‖w‖) :=
      mul_le_mul_of_nonneg_left hdist (by positivity)
    _ = _ := by field_simp [hr.ne'];ring

end RWZ.LowFrequencyBranchFirst.SpatialForcing
