import RWZ.BesselAffineFramePerturbationDisk

/-! Actual affine/disk/branch controls; no numerical oracle enters Lean. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

theorem bessel_affine_frame_control_center_point {R : ℝ} (hR : R ≠ 0) (t : ℝ) :
    besselAffineFrameDiskPoint (-(R : ℂ)) R t = besselFramePerturbationPoint 1 t := by
  unfold besselAffineFrameDiskPoint besselFramePerturbationPoint
  field_simp [Complex.ofReal_ne_zero.mpr hR]
  ring

theorem bessel_affine_frame_control_center_tangent {R : ℝ} (hR : R ≠ 0) :
    besselAffineFrameDiskTangent (-(R : ℂ)) R = Complex.I := by
  unfold besselAffineFrameDiskTangent
  field_simp [Complex.ofReal_ne_zero.mpr hR]

theorem bessel_affine_frame_control_nonreal_disk :
    ‖(-256 + (3 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I) + (256 : ℂ)‖ ≤ (1 : ℝ) := by
  norm_num [Complex.norm_def,Complex.normSq_apply]

theorem bessel_affine_frame_control_nonreal_strip :
    BesselAffineFrameStrip (besselAffineFrameDiskPoint (-256 + (3 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I) 256 16) := by
  apply bessel_affine_frame_disk_strip (A := 1) (by norm_num)
    (by norm_num [besselAffineFrameDiskCutoff]) bessel_affine_frame_control_nonreal_disk
  norm_num
  exact Real.le_sqrt_of_sq_le (by norm_num : (16 : ℝ) ^ 2 ≤ 256)

theorem bessel_affine_frame_control_nonreal_tangent :
    besselAffineFrameDiskTangent (-256 + (3 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I) 256 =
      (1 / 320 : ℂ) + (1277 / 1280 : ℂ) * Complex.I := by
  unfold besselAffineFrameDiskTangent
  norm_num [Complex.ext_iff]

theorem bessel_affine_frame_control_rejects_fixed_i :
    besselAffineFrameDiskTangent (-256 + (3 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I) 256 ≠ Complex.I := by
  rw [bessel_affine_frame_control_nonreal_tangent]
  intro h
  have hr := congrArg Complex.re h
  norm_num at hr

theorem bessel_affine_frame_control_wrong_initial_coordinate :
    (-2 * Complex.I) * besselAffineFrameMinus false - besselAffineFrameMinus true ≠ (1 : ℂ) := by
  norm_num [besselAffineFrameMinus, Complex.ext_iff]

theorem bessel_affine_frame_control_no_cutoff_origin :
    ‖(0 : ℂ) + (1 : ℂ)‖ ≤ (1 : ℝ) ∧ besselAffineFrameDiskPoint 0 1 0 = 0 ∧
      ¬ besselAffineFrameDiskCutoff 1 ≤ 1 := by
  norm_num [besselAffineFrameDiskPoint,besselAffineFrameDiskCutoff]

theorem bessel_affine_frame_control_zero_interaction (z0 d : ℂ) (t : ℝ) :
    besselAffineFrameInteraction z0 d (fun _ => 0) t = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [bessel_affine_frame_interaction_apply]
  simp

theorem bessel_affine_frame_control_zero_ordered (z0 d : ℂ) (b c : ℝ) (n : ℕ) (t : ℝ) :
    propagationTerm (fun u => besselAffineFrameCompletedInteraction z0 d b c (fun _ => 0) (b + u)) (n + 1) t = 0 := by
  simp [propagationTerm,besselAffineFrameCompletedInteraction,bessel_affine_frame_control_zero_interaction]

theorem bessel_affine_frame_control_zero_coordinates (z0 d : ℂ) (b c t : ℝ) :
    besselAffineFrameCoordinates z0 d b c (fun _ => 0) t = ContinuousLinearMap.id ℂ BesselFramePerturbationState := by
  unfold besselAffineFrameCoordinates propagationSeries
  rw [tsum_eq_single 0]
  · rfl
  · intro n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact bessel_affine_frame_control_zero_ordered z0 d b c m (t - b)

theorem bessel_affine_frame_control_zero_frame (z0 d : ℂ) (b c t : ℝ) :
    besselAffineFramePropagator z0 d b c (fun _ => 0) t = besselFramePerturbationFrame (besselAffineFramePoint z0 d t) := by
  simp [besselAffineFramePropagator,bessel_affine_frame_control_zero_coordinates]

#print axioms bessel_affine_frame_disk_error
#print axioms bessel_affine_frame_disk_both_columns
#print axioms bessel_affine_frame_actual_two_row_ode
#print axioms bessel_affine_frame_disk_strip
#print axioms bessel_affine_frame_operator_bounds
#print axioms bessel_affine_frame_disk_endpoint_units
#print axioms bessel_affine_frame_disk_endpoint_plane
#print axioms bessel_affine_frame_actual_mass_bound
#print axioms bessel_affine_frame_control_nonreal_strip
#print axioms bessel_affine_frame_control_zero_frame

end RWZ
