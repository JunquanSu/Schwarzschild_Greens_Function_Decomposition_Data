import RWZ.HorizonCriticalCollarLocal
import RWZ.HorizonFloquet
import RWZ.CriticalCollarPotentialRadius
import RWZ.BesselAffineFramePerturbationGeometry

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

noncomputable def horizonCriticalCollarPoint (R t : ℝ) : ℂ :=
  horizonCriticalPoint-(1-Complex.I*(t:ℂ))/(R:ℂ)
noncomputable def horizonCriticalScaled (s : ℂ) (R t : ℝ) : ℂ :=
  -s*horizonCriticalOffset (horizonCriticalCollarPoint R t)

theorem horizon_critical_collar_point_re (R t : ℝ) : (horizonCriticalCollarPoint R t).re= -1/R := by
  simp [horizonCriticalCollarPoint,horizonCriticalPoint,Complex.div_re,Complex.normSq_ofReal]
  ring

theorem horizon_critical_collar_point_left {R : ℝ} (hR : 0<R) (t : ℝ) :
    (horizonCriticalCollarPoint R t).re<0 := by
  rw [horizon_critical_collar_point_re]
  exact div_neg_of_neg_of_pos (by norm_num) hR

theorem horizon_critical_collar_point_radius {R : ℝ} (hR : 0<R) (t : ℝ) :
    ‖horizonCriticalCollarPoint R t-horizonCriticalPoint‖≤(1+|t|)/R := by
  have hb := norm_sub_le (1:ℂ) (Complex.I*(t:ℂ))
  simp only [norm_one,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] at hb
  simp only [horizonCriticalCollarPoint,sub_sub_cancel_left,norm_neg,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hR]
  exact div_le_div_of_nonneg_right hb hR.le

/-- Exact SAME affine coordinate as the frozen Bessel frame, despite the
opposite physical side and the essential scaling frequency -s. -/
theorem horizon_critical_collar_affine (s : ℂ) (R t : ℝ) :
    horizonCriticalScaled s R t=besselAffineFrameDiskPoint s R t := by
  unfold horizonCriticalScaled horizonCriticalOffset horizonCriticalCollarPoint besselAffineFrameDiskPoint
  ring

theorem horizon_critical_collar_scaled_nonzero {s : ℂ} {R : ℝ} (hs : s ≠ 0) (hR : R ≠ 0) (t : ℝ) :
    horizonCriticalScaled s R t ≠ 0 := by
  rw [horizon_critical_collar_affine]
  apply mul_ne_zero (div_ne_zero hs (Complex.ofReal_ne_zero.mpr hR))
  intro he
  have hr := congrArg Complex.re he
  norm_num [Complex.mul_re] at hr

/-- PURE radius cutoff reused from the right packet. No right potential
or right inverse value occurs in this actual LEFT-domain conclusion. -/
theorem horizon_critical_collar_eventually_local (a : ℝ) :
    ∃ R0 : ℝ, 0<R0 ∧ ∀ R : ℝ, R0≤R → 0<R ∧ 2*a≤R ∧
      ∀ t : ℝ, |t|≤sqrt R → HorizonCriticalLocal (horizonCriticalCollarPoint R t) := by
  obtain ⟨ε,hε,hb⟩ := horizon_critical_collar_local_region
  refine ⟨criticalCollarRadiusCutoff ε a,(critical_collar_radius_cutoff hε le_rfl).1,?_⟩
  intro R hR
  obtain ⟨hp,ha,hs⟩ := critical_collar_radius_cutoff hε hR
  refine ⟨hp,ha,?_⟩
  intro t ht
  apply hb _ (horizon_critical_collar_point_left hp t)
  exact (horizon_critical_collar_point_radius hp t).trans_lt
    ((div_le_div_of_nonneg_right (by linarith : 1+|t|≤1+sqrt R) hp.le).trans_lt hs)

theorem horizon_critical_collar_path_derivative (R t : ℝ) :
    HasDerivAt (horizonCriticalCollarPoint R) (Complex.I/(R:ℂ)) t := by
  unfold horizonCriticalCollarPoint
  convert ((hasDerivAt_const t (1:ℂ)).sub
    ((hasDerivAt_id t).ofReal_comp.const_mul Complex.I)).div_const (R:ℂ) |>.const_sub horizonCriticalPoint using 1
  <;> simp
  <;> ring

theorem horizon_critical_collar_scaled_derivative (s : ℂ) (R t : ℝ) :
    HasDerivAt (horizonCriticalScaled s R) (besselAffineFrameDiskTangent s R) t := by
  have hd := ((horizon_critical_collar_path_derivative R t).sub_const horizonCriticalPoint).const_mul (-s)
  convert hd using 1
  unfold besselAffineFrameDiskTangent
  ring

theorem horizon_critical_collar_floquet_path (R t : ℝ) :
    horizonCriticalCollarPoint R t=horizonFloquetPath (1/R) (Real.pi+t/R) := by
  unfold horizonCriticalCollarPoint horizonCriticalPoint horizonFloquetPath
  push_cast
  ring

theorem horizon_critical_collar_orientation {R : ℝ} (hR : 0<R) {t u : ℝ} (htu : t<u) :
    (horizonCriticalCollarPoint R t).im<(horizonCriticalCollarPoint R u).im := by
  have he (v : ℝ) : (horizonCriticalCollarPoint R v).im=Real.pi+v/R := by
    rw [horizon_critical_collar_floquet_path]
    simp [horizonFloquetPath]
  rw [he,he]
  exact add_lt_add_left ((div_lt_div_iff_of_pos_right hR).mpr htu) _

end RWZ
