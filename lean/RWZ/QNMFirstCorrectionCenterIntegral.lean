import RWZ.QNMFirstCorrectionFiniteMatrix

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric MeasureTheory intervalIntegral
open scoped Topology

theorem downward_parameter (f : ℂ→ℂ) (T : ℝ) :
    (∫t in (-T)..T,f (rightPoint t))=
      I*(-I*(∫y in (-T)..T,f (1+(y:ℂ)*I))) := by
  have he : (fun t : ℝ=>f (rightPoint t))=(fun t : ℝ=>(fun y : ℝ=>f (1+(y:ℂ)*I)) (-t)) := by
    funext t
    congr 1
    unfold rightPoint
    push_cast
    ring
  have hn := intervalIntegral.integral_comp_neg (f:=fun y : ℝ=>f (1+(y:ℂ)*I)) (a:=-T) (b:=T)
  simp only [neg_neg] at hn
  rw [he,hn]
  ring_nf
  simp [I_sq]
  congr 1
  funext y
  rw [mul_comm I]

theorem kernel_path_continuous : Continuous (fun t : ℝ=>regularSquareKernel (rightPoint t)) := by
  have hpoint : Continuous rightPoint := by unfold rightPoint;fun_prop
  exact continuous_iff_continuousAt.mpr (fun t=>
    (regular_square_differentiable_right (by rw [right_point_re];norm_num)).continuousAt.comp hpoint.continuousAt)

theorem passive_path_continuous (b : Bool) : Continuous (fun t : ℝ=>passiveKernel b (rightPoint t)) := by
  have hpoint : Continuous rightPoint := by unfold rightPoint;fun_prop
  exact continuous_iff_continuousAt.mpr (fun t=>
    (passive_differentiable b (by rw [right_point_re];norm_num)).continuousAt.comp hpoint.continuousAt)

/-- Exact equality of the original finite first-profile integral and the
oriented, fully normalized actual Bessel matrix. -/
theorem center_profile_integral_exact (ell : ℕ) {R : ℝ} (hR : 0<R) (δ : ℝ) :
    centerProfileIntegral ell R δ=(1/(sqrt R:ℂ)) • finiteBesselOperator ell (δ*R) := by
  have hr : (sqrt R:ℂ)≠0 := by exact_mod_cast (sqrt_pos.mpr hR).ne'
  have hreg : IntervalIntegrable (fun t : ℝ=>regularSquareKernel (rightPoint t) • regularMatrix) volume (-δ*R) (δ*R) :=
    (kernel_path_continuous.smul continuous_const).intervalIntegrable _ _
  have hcross : IntervalIntegrable (fun t : ℝ=>passiveKernel false (rightPoint t) • crossMatrix) volume (-δ*R) (δ*R) :=
    ((passive_path_continuous false).smul continuous_const).intervalIntegrable _ _
  have hsquare : IntervalIntegrable (fun t : ℝ=>passiveKernel true (rightPoint t) • recessiveMatrix) volume (-δ*R) (δ*R) :=
    ((passive_path_continuous true).smul continuous_const).intervalIntegrable _ _
  unfold centerProfileIntegral
  simp_rw [center_interaction_matrix ell hR]
  rw [intervalIntegral.integral_smul,intervalIntegral.integral_add (hreg.add hcross) hsquare,
    intervalIntegral.integral_add hreg hcross,
    intervalIntegral.integral_smul_const,intervalIntegral.integral_smul_const,intervalIntegral.integral_smul_const]
  have hreg' : (∫t in (-δ*R)..(δ*R),regularSquareKernel (rightPoint t))=I*shiftedDown (δ*R) := by
    simpa only [neg_mul,shiftedDown] using downward_parameter regularSquareKernel (δ*R)
  have hcross' : (∫t in (-δ*R)..(δ*R),passiveKernel false (rightPoint t))=I*passiveDown false (δ*R) := by
    simpa only [neg_mul,passiveDown] using downward_parameter (passiveKernel false) (δ*R)
  have hsquare' : (∫t in (-δ*R)..(δ*R),passiveKernel true (rightPoint t))=I*passiveDown true (δ*R) := by
    simpa only [neg_mul,passiveDown] using downward_parameter (passiveKernel true) (δ*R)
  rw [hreg',hcross',hsquare']
  unfold finiteBesselOperator stokesScalar
  simp only [smul_add,smul_smul]
  have hid (z : ℂ) : (-sourceLambda ell/(2*(sqrt R:ℂ)))*(I*z)=
      (1/(sqrt R:ℂ))*(-I*sourceLambda ell/2*z) := by ring
  simp only [hid]

end RWZ.QNMFirstCorrection
