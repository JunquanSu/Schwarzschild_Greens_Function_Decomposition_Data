import RWZ.HorizonRadialCompanionGauge
import RWZ.OriginRadialLogBranches

namespace RWZ.HorizonRadialCompanion
open Set Filter Metric Complex
open scoped Topology

noncomputable def upperLog (q : ℂ) : ℂ := Complex.log (-q)+(Real.pi:ℂ)*Complex.I
noncomputable def lowerLog (q : ℂ) : ℂ := Complex.log (-q)-(Real.pi:ℂ)*Complex.I
noncomputable def coordinate (logBranch : ℂ→ℂ) (q : ℂ) : ℂ := 1+q+logBranch q

theorem upper_log_hasDeriv {q : ℂ} (hq : -q∈Complex.slitPlane) : HasDerivAt upperLog q⁻¹ q :=
  (OriginRadialLog.negative_log_hasDeriv hq).add_const ((Real.pi:ℂ)*Complex.I)

theorem lower_log_hasDeriv {q : ℂ} (hq : -q∈Complex.slitPlane) : HasDerivAt lowerLog q⁻¹ q :=
  (OriginRadialLog.negative_log_hasDeriv hq).sub_const ((Real.pi:ℂ)*Complex.I)

theorem upper_log_overlap {q : ℂ} (hi : 0<q.im) : upperLog q=Complex.log q := by
  have h := OriginRadialLog.negative_log_upper hi
  unfold OriginRadialLog.negativeLog OriginRadialLog.upperLog at h
  unfold upperLog
  linear_combination h

theorem lower_log_overlap {q : ℂ} (hi : q.im<0) : lowerLog q=Complex.log q := by
  have h := OriginRadialLog.negative_log_lower hi
  unfold OriginRadialLog.negativeLog OriginRadialLog.lowerLog at h
  unfold lowerLog
  linear_combination h

theorem upper_log_exp {q : ℂ} (hq : -q∈Complex.slitPlane) : Complex.exp (upperLog q)=q := by
  rw [upperLog,Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero hq),Complex.exp_pi_mul_I]
  ring

theorem lower_log_exp {q : ℂ} (hq : -q∈Complex.slitPlane) : Complex.exp (lowerLog q)=q := by
  rw [lowerLog,Complex.exp_sub,Complex.exp_log (Complex.slitPlane_ne_zero hq),Complex.exp_pi_mul_I]
  ring

theorem coordinate_hasDeriv {logBranch : ℂ→ℂ} {q : ℂ} (hq : q≠0)
    (hl : HasDerivAt logBranch q⁻¹ q) : HasDerivAt (coordinate logBranch) ((1+q)/q) q := by
  have hd := ((hasDerivAt_id q).const_add 1).add hl
  apply hd.congr_deriv
  field_simp [hq]
  ring

theorem coordinate_exp {logBranch : ℂ→ℂ} {q : ℂ} (he : Complex.exp (logBranch q)=q) :
    Complex.exp (coordinate logBranch q)=q*Complex.exp (1+q) := by
  rw [coordinate,Complex.exp_add,he,mul_comm]

theorem actual_argument_coordinate {logBranch : ℂ→ℂ} {q : ℂ} (he : Complex.exp (logBranch q)=q) :
    -Complex.exp (coordinate logBranch q)=argument q := by
  rw [coordinate_exp he]
  unfold argument HorizonObstructionLeaver.horizonCoordinate
  ring

theorem coordinate_real_negative {logBranch : ℂ→ℂ} {q : ℂ} (hq : ‖q‖<radius)
    (he : Complex.exp (logBranch q)=q) : (coordinate logBranch q).re<0 := by
  apply Real.exp_lt_one_iff.mp
  calc
    Real.exp (coordinate logBranch q).re=‖-Complex.exp (coordinate logBranch q)‖ := by simp only [norm_neg,Complex.norm_exp]
    _=‖argument q‖ := by rw [actual_argument_coordinate he]
    _<1 := argument_bound hq

theorem actual_coordinate_upper_lower (q : ℂ) :
    coordinate upperLog q=coordinate lowerLog q+2*(Real.pi:ℂ)*Complex.I := by
  unfold coordinate upperLog lowerLog
  ring

end RWZ.HorizonRadialCompanion
