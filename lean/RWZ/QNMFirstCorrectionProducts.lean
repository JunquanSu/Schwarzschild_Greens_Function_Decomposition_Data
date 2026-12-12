import RWZ.QNMFirstCorrectionGeometry

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def columnProduct (b c : Bool) (z : ℂ) : ℂ :=
  besselFramePerturbationColumn b z*besselFramePerturbationColumn c z

theorem column_product_derivative (b c : Bool) {z : ℂ} (hz : BesselAffineFrameStrip z) :
    HasDerivAt (columnProduct b c)
      (besselFramePerturbationFirst b z*besselFramePerturbationColumn c z+
        besselFramePerturbationColumn b z*besselFramePerturbationFirst c z) z :=
  (bessel_frame_perturbation_column_hasDerivAt b (bessel_affine_frame_strip_reflected_slit hz)).mul
    (bessel_frame_perturbation_column_hasDerivAt c (bessel_affine_frame_strip_reflected_slit hz))

theorem column_product_derivative_bound (b c : Bool) {z : ℂ} (hz : BesselAffineFrameStrip z) :
    ‖besselFramePerturbationFirst b z*besselFramePerturbationColumn c z+
        besselFramePerturbationColumn b z*besselFramePerturbationFirst c z‖≤2*besselAffineFrameBound^2 := by
  have hF : 0≤besselAffineFrameBound := zero_le_one.trans bessel_affine_frame_bound_spec.1
  have hp := bessel_affine_frame_bound_spec.2
  have h1 : ‖besselFramePerturbationFirst b z‖≤besselAffineFrameBound := hp true b z hz
  have h2 : ‖besselFramePerturbationColumn c z‖≤besselAffineFrameBound := hp false c z hz
  have h3 : ‖besselFramePerturbationColumn b z‖≤besselAffineFrameBound := hp false b z hz
  have h4 : ‖besselFramePerturbationFirst c z‖≤besselAffineFrameBound := hp true c z hz
  exact (norm_add_le _ _).trans (by
    rw [norm_mul,norm_mul]
    have ha := mul_le_mul h1 h2 (norm_nonneg _) hF
    have hb := mul_le_mul h3 h4 (norm_nonneg _) hF
    nlinarith only [ha,hb])

theorem core_ball_strip (t : ℝ) {z : ℂ}
    (hz : z∈closedBall (besselFramePerturbationPoint 1 t) (1/4)) : BesselAffineFrameStrip z := by
  have hd : ‖z-besselFramePerturbationPoint 1 t‖≤1/4 := by simpa only [mem_closedBall,dist_eq_norm] using hz
  have hr := abs_le.mp ((Complex.abs_re_le_norm (z-besselFramePerturbationPoint 1 t)).trans hd)
  simp only [Complex.sub_re,besselFramePerturbationPoint,Complex.add_re,Complex.neg_re,
    Complex.ofReal_re,Complex.mul_re,I_re,I_im,Complex.ofReal_im,zero_mul,one_mul,sub_zero,add_zero] at hr
  constructor <;> linarith only [hr.1,hr.2]

/-- True spatial Lipschitz control from actual BOTH rows. This will be
integrated against the physical first-profile L1 weight, not interval length. -/
theorem column_product_lipschitz (b c : Bool) (t : ℝ) {z : ℂ}
    (hz : ‖z-besselFramePerturbationPoint 1 t‖≤1/4) :
    ‖columnProduct b c z-columnProduct b c (besselFramePerturbationPoint 1 t)‖≤
      (2*besselAffineFrameBound^2)*‖z-besselFramePerturbationPoint 1 t‖ := by
  apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu=>(column_product_derivative b c (core_ball_strip t hu)).hasDerivWithinAt)
    (fun u hu=>column_product_derivative_bound b c (core_ball_strip t hu))
    (convex_closedBall (besselFramePerturbationPoint 1 t) (1/4))
  · exact mem_closedBall_self (by norm_num)
  · simpa only [mem_closedBall,dist_eq_norm] using hz

theorem disk_distance_weighted {a R : ℝ} {s : ℂ} (hR : 0<R)
    (hs : ‖s+(R:ℂ)‖≤a) (t : ℝ) :
    ‖besselAffineFrameDiskPoint s R t-besselFramePerturbationPoint 1 t‖≤
      (a/R)*‖1-I*(t:ℂ)‖ := by
  have he : besselAffineFrameDiskPoint s R t-besselFramePerturbationPoint 1 t=
      ((s+(R:ℂ))/(R:ℂ))*(1-I*(t:ℂ)) := by
    unfold besselAffineFrameDiskPoint besselFramePerturbationPoint
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hR.ne']
    ring
  rw [he,norm_mul,norm_div]
  have hn : ‖(R:ℂ)‖=R := by simp [abs_of_pos hR]
  rw [hn]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs hR.le) (norm_nonneg _)

end RWZ.QNMFirstCorrection
