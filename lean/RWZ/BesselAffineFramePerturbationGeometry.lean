import RWZ.BesselAffineFramePerturbation

/-! Explicit automatic geometry on the WHOLE fixed closed frequency disk.
No physical potential or endpoint state bound is imported here. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

noncomputable def besselAffineFrameDiskCutoff (A : ℝ) : ℝ := max 1 (64 * (A + 1) ^ 2)

theorem bessel_affine_frame_cutoff_scalar {A R : ℝ} (hA : 0 ≤ A)
    (hR : besselAffineFrameDiskCutoff A ≤ R) :
    1 ≤ R ∧ 8 * (A + 1) ≤ Real.sqrt R ∧ A / R ≤ 1 / 8 ∧ A / Real.sqrt R ≤ 1 / 8 := by
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR2 : 64 * (A + 1) ^ 2 ≤ R := (le_max_right _ _).trans hR
  have hRp : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hR1
  have hs : 0 < Real.sqrt R := Real.sqrt_pos.2 hRp
  have hsq := Real.sq_sqrt hRp.le
  have h8 : 8 * (A + 1) ≤ Real.sqrt R := by
    nlinarith only [hR2, hsq, Real.sqrt_nonneg R, hA]
  have hsr : Real.sqrt R ≤ R := by nlinarith only [hsq, hR1, Real.sqrt_nonneg R]
  have har : A / R ≤ A / Real.sqrt R := div_le_div_of_nonneg_left hA hs hsr
  have has : A / Real.sqrt R ≤ 1 / 8 := (div_le_iff₀ hs).2 (by linarith only [h8])
  exact ⟨hR1,h8,har.trans has,has⟩

theorem bessel_affine_frame_disk_ratio {A R : ℝ} {s : ℂ} (hA : 0 ≤ A)
    (hR : besselAffineFrameDiskCutoff A ≤ R) (hs : ‖s + (R : ℂ)‖ ≤ A) :
    (1 / 2 : ℝ) ≤ ‖s / (R : ℂ)‖ ∧ ‖s / (R : ℂ)‖ ≤ 2 := by
  have hc := bessel_affine_frame_cutoff_scalar hA hR
  have hRp : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hc.1
  have hnR : ‖(R : ℂ)‖ = R := by simp [abs_of_pos hRp]
  have hu := norm_sub_le (s + (R : ℂ)) (R : ℂ)
  have hl := norm_sub_le (s + (R : ℂ)) s
  simp only [add_sub_cancel_right, add_sub_cancel_left, hnR] at hu hl
  have haR : A ≤ (1 / 8 : ℝ) * R := (div_le_iff₀ hRp).1 hc.2.2.1
  rw [norm_div, hnR]
  constructor
  · apply (le_div_iff₀ hRp).2
    nlinarith only [hl, hs, haR, hRp]
  · apply (div_le_iff₀ hRp).2
    nlinarith only [hu, hs, haR, hRp]

theorem bessel_affine_frame_disk_distance {A R t : ℝ} {s : ℂ} (hA : 0 ≤ A)
    (hR : besselAffineFrameDiskCutoff A ≤ R) (hs : ‖s + (R : ℂ)‖ ≤ A)
    (ht : |t| ≤ Real.sqrt R) :
    ‖besselAffineFrameDiskPoint s R t - besselFramePerturbationPoint 1 t‖ ≤ 1 / 4 := by
  have hc := bessel_affine_frame_cutoff_scalar hA hR
  have hRp : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hc.1
  have hsp : 0 < Real.sqrt R := Real.sqrt_pos.2 hRp
  have hnR : ‖(R : ℂ)‖ = R := by simp [abs_of_pos hRp]
  have he : besselAffineFrameDiskPoint s R t - besselFramePerturbationPoint 1 t =
      ((s + (R : ℂ)) / (R : ℂ)) * (1 - Complex.I * (t : ℂ)) := by
    unfold besselAffineFrameDiskPoint besselFramePerturbationPoint
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hRp.ne']
    ring
  have hbase : ‖(1 : ℂ) - Complex.I * (t : ℂ)‖ ≤ 1 + |t| := by
    simpa [norm_mul] using norm_sub_le (1 : ℂ) (Complex.I * (t : ℂ))
  have hδ : ‖(s + (R : ℂ)) / (R : ℂ)‖ ≤ A / R := by
    rw [norm_div, hnR]
    exact div_le_div_of_nonneg_right hs hRp.le
  rw [he, norm_mul]
  calc
    _ ≤ (A / R) * (1 + |t|) := mul_le_mul hδ hbase (norm_nonneg _) (div_nonneg hA hRp.le)
    _ ≤ (A / R) * (1 + Real.sqrt R) := mul_le_mul_of_nonneg_left (by linarith only [ht]) (div_nonneg hA hRp.le)
    _ = A / R + A / Real.sqrt R := by
      field_simp [hRp.ne', hsp.ne']
      have hh := congrArg (fun x : ℝ => A * x) (Real.sq_sqrt hRp.le)
      dsimp only at hh
      linear_combination R * hh
    _ ≤ 1 / 4 := by linarith only [hc.2.2.1,hc.2.2.2]

theorem bessel_affine_frame_disk_strip {A R t : ℝ} {s : ℂ} (hA : 0 ≤ A)
    (hR : besselAffineFrameDiskCutoff A ≤ R) (hs : ‖s + (R : ℂ)‖ ≤ A)
    (ht : |t| ≤ Real.sqrt R) : BesselAffineFrameStrip (besselAffineFrameDiskPoint s R t) := by
  have hd := bessel_affine_frame_disk_distance hA hR hs ht
  have hr := abs_le.mp ((Complex.abs_re_le_norm
    (besselAffineFrameDiskPoint s R t - besselFramePerturbationPoint 1 t)).trans hd)
  simp only [Complex.sub_re, besselFramePerturbationPoint, Complex.add_re, Complex.neg_re,
    Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul,
    one_mul, sub_zero, add_zero] at hr
  constructor <;> linarith only [hr.1,hr.2]

theorem bessel_affine_frame_disk_clearance {A R : ℝ} {s : ℂ} (hA : 0 ≤ A)
    (hR : besselAffineFrameDiskCutoff A ≤ R) (hs : ‖s + (R : ℂ)‖ ≤ A) (t : ℝ) :
    ‖besselFramePerturbationPoint 1 t‖ / 2 ≤ ‖besselAffineFrameDiskPoint s R t‖ := by
  have hh := (bessel_affine_frame_disk_ratio hA hR hs).1
  have he : (1 : ℂ) - Complex.I * (t : ℂ) = -besselFramePerturbationPoint 1 t := by
    unfold besselFramePerturbationPoint
    push_cast
    ring
  rw [besselAffineFrameDiskPoint, norm_mul, he, norm_neg]
  have hm := mul_le_mul_of_nonneg_right hh (norm_nonneg (besselFramePerturbationPoint 1 t))
  nlinarith only [hm]

theorem bessel_affine_frame_disk_tangent_bound {A R : ℝ} {s : ℂ} (hA : 0 ≤ A)
    (hR : besselAffineFrameDiskCutoff A ≤ R) (hs : ‖s + (R : ℂ)‖ ≤ A) :
    ‖besselAffineFrameDiskTangent s R‖ ≤ 2 := by
  have he : besselAffineFrameDiskTangent s R = -Complex.I * (s / (R : ℂ)) := by
    unfold besselAffineFrameDiskTangent
    ring
  rw [he, norm_mul, norm_neg, norm_I, one_mul]
  exact (bessel_affine_frame_disk_ratio hA hR hs).2

theorem bessel_affine_frame_cutoff_two_radius {A R : ℝ} (hA : 0 ≤ A)
    (hR : besselAffineFrameDiskCutoff A ≤ R) : 0 < R ∧ 2 * A ≤ R := by
  have hh := bessel_affine_frame_cutoff_scalar hA hR
  have hRp : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hh.1
  have haR := (div_le_iff₀ hRp).1 hh.2.2.1
  exact ⟨hRp, by nlinarith only [haR,hRp]⟩

theorem bessel_affine_frame_baseline_norm (t : ℝ) :
    ‖besselFramePerturbationPoint 1 t‖ = Real.sqrt (1 + t ^ 2) := by
  simp [besselFramePerturbationPoint, Complex.norm_def, Complex.normSq_apply, pow_two]

noncomputable def besselAffineFrameEndpointTime (start : Bool) (R : ℝ) : ℝ :=
  if start then -Real.sqrt R else Real.sqrt R

theorem bessel_affine_frame_endpoint_time (start : Bool) (R : ℝ) :
    |besselAffineFrameEndpointTime start R| ≤ Real.sqrt R := by
  cases start <;> simp [besselAffineFrameEndpointTime, abs_of_nonneg (Real.sqrt_nonneg R)]

theorem bessel_affine_frame_endpoint_height (start : Bool) {A R : ℝ} {s : ℂ} (hA : 0 ≤ A)
    (hR : besselAffineFrameDiskCutoff A ≤ R) (hs : ‖s + (R : ℂ)‖ ≤ A) :
    BesselUnitConnectionHalf start (-besselAffineFrameDiskPoint s R (besselAffineFrameEndpointTime start R)) ∧
      Real.sqrt R / 2 ≤ |(besselAffineFrameDiskPoint s R (besselAffineFrameEndpointTime start R)).im| ∧
      2 ≤ |(besselAffineFrameDiskPoint s R (besselAffineFrameEndpointTime start R)).im| := by
  have hc := bessel_affine_frame_cutoff_scalar hA hR
  have h8 : 8 ≤ Real.sqrt R := by linarith only [hc.2.1,hA]
  have hd := bessel_affine_frame_disk_distance hA hR hs (bessel_affine_frame_endpoint_time start R)
  have hi := abs_le.mp ((Complex.abs_im_le_norm
    (besselAffineFrameDiskPoint s R (besselAffineFrameEndpointTime start R) -
      besselFramePerturbationPoint 1 (besselAffineFrameEndpointTime start R))).trans hd)
  simp only [Complex.sub_im, besselFramePerturbationPoint, Complex.add_im, Complex.neg_im,
    Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    zero_mul, one_mul, neg_zero, zero_add] at hi
  cases start
  · simp only [besselAffineFrameEndpointTime, Bool.false_eq_true, if_false] at hi ⊢
    have hp : 0 < (besselAffineFrameDiskPoint s R (Real.sqrt R)).im := by linarith only [hi.1,h8]
    simp only [BesselUnitConnectionHalf, Bool.false_eq_true, if_false, Complex.neg_im]
    rw [abs_of_pos hp]
    exact ⟨by linarith only [hp], by linarith only [hi.1,h8], by linarith only [hi.1,h8]⟩
  · simp only [besselAffineFrameEndpointTime, if_true] at hi ⊢
    have hn : (besselAffineFrameDiskPoint s R (-Real.sqrt R)).im < 0 := by linarith only [hi.2,h8]
    simp only [BesselUnitConnectionHalf, if_true, Complex.neg_im]
    rw [abs_of_neg hn]
    exact ⟨by linarith only [hn], by linarith only [hi.2,h8], by linarith only [hi.2,h8]⟩

end RWZ
