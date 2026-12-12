import RWZ.BesselAffineFramePerturbationDisk
import RWZ.CriticalCollarPotential

namespace RWZ.QNMFirstCorrection
open Real Complex Set Filter Metric
open scoped Topology

/-- Long, but physically local, first-variation window. -/
noncomputable def window (δ R : ℝ) : Set ℝ := Icc (-δ*R) (δ*R)

theorem long_disk_distance {a R δ t : ℝ} {s : ℂ} (ha : 0≤a)
    (hR : besselAffineFrameDiskCutoff a≤R) (hs : ‖s+(R:ℂ)‖≤a)
    (hδ : 0≤δ) (hδa : 8*(a+1)*δ≤1) (ht : |t|≤δ*R) :
    ‖besselAffineFrameDiskPoint s R t-besselFramePerturbationPoint 1 t‖≤1/4 := by
  have hc := bessel_affine_frame_cutoff_scalar ha hR
  have hRp : 0<R := zero_lt_one.trans_le hc.1
  have hnR : ‖(R:ℂ)‖=R := by simp [abs_of_pos hRp]
  have he : besselAffineFrameDiskPoint s R t-besselFramePerturbationPoint 1 t=
      ((s+(R:ℂ))/(R:ℂ))*(1-I*(t:ℂ)) := by
    unfold besselAffineFrameDiskPoint besselFramePerturbationPoint
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hRp.ne']
    ring
  have hbase : ‖(1:ℂ)-I*(t:ℂ)‖≤1+|t| := by
    simpa [norm_mul] using norm_sub_le (1:ℂ) (I*(t:ℂ))
  have hratio : ‖(s+(R:ℂ))/(R:ℂ)‖≤a/R := by
    rw [norm_div,hnR]
    exact div_le_div_of_nonneg_right hs hRp.le
  have hsmall : a*δ≤1/8 := by nlinarith only [hδa,hδ]
  rw [he,norm_mul]
  calc
    _≤(a/R)*(1+|t|) := mul_le_mul hratio hbase (norm_nonneg _) (div_nonneg ha hRp.le)
    _≤(a/R)*(1+δ*R) := mul_le_mul_of_nonneg_left (by linarith only [ht]) (div_nonneg ha hRp.le)
    _=a/R+a*δ := by field_simp;ring
    _≤1/4 := by linarith only [hc.2.2.1,hsmall]

theorem long_disk_strip {a R δ t : ℝ} {s : ℂ} (ha : 0≤a)
    (hR : besselAffineFrameDiskCutoff a≤R) (hs : ‖s+(R:ℂ)‖≤a)
    (hδ : 0≤δ) (hδa : 8*(a+1)*δ≤1) (ht : |t|≤δ*R) :
    BesselAffineFrameStrip (besselAffineFrameDiskPoint s R t) := by
  have hd := long_disk_distance ha hR hs hδ hδa ht
  have hr := abs_le.mp ((Complex.abs_re_le_norm
    (besselAffineFrameDiskPoint s R t-besselFramePerturbationPoint 1 t)).trans hd)
  simp only [Complex.sub_re,besselFramePerturbationPoint,Complex.add_re,Complex.neg_re,
    Complex.ofReal_re,Complex.mul_re,I_re,I_im,Complex.ofReal_im,zero_mul,one_mul,sub_zero,add_zero] at hr
  constructor <;> linarith only [hr.1,hr.2]

theorem long_path_strip {a R δ : ℝ} {s : ℂ} (ha : 0≤a)
    (hR : besselAffineFrameDiskCutoff a≤R) (hs : ‖s+(R:ℂ)‖≤a)
    (hδ : 0≤δ) (hδa : 8*(a+1)*δ≤1) :
    ∀t∈window δ R,BesselAffineFrameStrip
      (besselAffineFramePoint (s/(R:ℂ)) (besselAffineFrameDiskTangent s R) t) := by
  intro t ht
  rw [←bessel_affine_frame_disk_point_affine]
  exact long_disk_strip ha hR hs hδ hδa
    (abs_le.mpr (by simpa only [window,mem_Icc,neg_mul] using ht))

theorem long_path_clearance {a R δ : ℝ} {s : ℂ} (ha : 0≤a)
    (hR : besselAffineFrameDiskCutoff a≤R) (hs : ‖s+(R:ℂ)‖≤a) :
    ∀t∈window δ R,‖besselFramePerturbationPoint 1 t‖/2≤
      ‖besselAffineFramePoint (s/(R:ℂ)) (besselAffineFrameDiskTangent s R) t‖ := by
  intro t _
  rw [←bessel_affine_frame_disk_point_affine]
  exact bessel_affine_frame_disk_clearance ha hR hs t

noncomputable def longCoordinates (s : ℂ) (R δ : ℝ) (q : ℝ→ℂ) :=
  besselAffineFrameCoordinates (s/(R:ℂ)) (besselAffineFrameDiskTangent s R) (-δ*R) (δ*R) q

noncomputable def longPropagator (s : ℂ) (R δ : ℝ) (q : ℝ→ℂ) :=
  besselAffineFramePropagator (s/(R:ℂ)) (besselAffineFrameDiskTangent s R) (-δ*R) (δ*R) q

theorem actual_point_dictionary (R t : ℝ) :
    besselAffineFramePhysicalX R t=criticalCollarPoint R t := by
  simp [besselAffineFramePhysicalX,criticalCollarPoint,criticalExteriorDomainPoint]

theorem actual_scaled_dictionary (s : ℂ) (R t : ℝ) :
    besselAffineFrameDiskPoint s R t=criticalCollarScaled s R t := by
  unfold besselAffineFrameDiskPoint criticalCollarScaled
  ring

end RWZ.QNMFirstCorrection
