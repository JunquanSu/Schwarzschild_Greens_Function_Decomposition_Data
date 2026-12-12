import RWZ.BesselAffineFramePerturbationUnits
import RWZ.BesselAffineFramePerturbationGeometry

/-! Actual finite BOTH-row endpoint unit errors throughout the whole closed
frequency disk. The coefficients are derived from the actual unit functions. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

theorem bessel_affine_frame_inverse_height {x u : ℝ} (hx : 0 < x) (hu : 2 ≤ u) (hxu : x / 2 ≤ u) :
    24 / u ^ 2 + 3 / u ≤ 54 / x := by
  have hup : 0 < u := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hu
  have hus : u ≤ u ^ 2 := by nlinarith only [hu]
  have hh := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 24) hup hus
  have hi : 27 / u ≤ 54 / x := (div_le_div_iff₀ hup hx).2 (by nlinarith only [hxu])
  have ht : 24 / u ^ 2 + 3 / u ≤ 27 / u := by
    have he : 24 / u + 3 / u = 27 / u := by ring
    linarith only [hh, he]
  exact ht.trans hi

theorem bessel_affine_frame_unit_error_bound {z : ℂ} {x : ℝ} (hx : 0 < x)
    (hr : |z.re| ≤ 2) (hy : 2 ≤ |z.im|) (hxy : x / 2 ≤ |z.im|) :
    besselAffineFrameUnitError z ≤ (162 * Real.exp 2 * ‖besselSecondUnitConstant⁻¹‖) / x := by
  have hn : 2 ≤ ‖z‖ := hy.trans (Complex.abs_im_le_norm z)
  have hxn : x / 2 ≤ ‖z‖ := hxy.trans (Complex.abs_im_le_norm z)
  have htY := bessel_affine_frame_inverse_height hx hy hxy
  have htN := bessel_affine_frame_inverse_height hx hn hxn
  have he : Real.exp z.re ≤ Real.exp 2 := Real.exp_le_exp.mpr ((le_abs_self z.re).trans hr)
  have hP : besselUnitConnectionStripError 2 |z.im| ≤
      (108 * Real.exp 2 * ‖besselSecondUnitConstant⁻¹‖) / x := by
    unfold besselUnitConnectionStripError
    have hh := mul_le_mul_of_nonneg_left htY
      (by positivity : 0 ≤ 2 * Real.exp 2 * ‖besselSecondUnitConstant⁻¹‖)
    convert hh using 1
    ring
  have hK : besselAffineFrameKError (-z) ≤
      (54 * Real.exp 2 * ‖besselSecondUnitConstant⁻¹‖) / x := by
    have hh := mul_le_mul
      (mul_le_mul_of_nonneg_right he (norm_nonneg besselSecondUnitConstant⁻¹)) htN
      (by positivity) (by positivity)
    unfold besselAffineFrameKError
    simp only [Complex.neg_re, neg_neg, norm_neg]
    convert hh using 1 <;> ring
  unfold besselAffineFrameUnitError
  have heq : (108 * Real.exp 2 * ‖besselSecondUnitConstant⁻¹‖) / x +
      (54 * Real.exp 2 * ‖besselSecondUnitConstant⁻¹‖) / x =
      (162 * Real.exp 2 * ‖besselSecondUnitConstant⁻¹‖) / x := by ring
  linarith only [hP,hK,heq]

theorem bessel_affine_frame_disk_endpoint_units (first start b : Bool) {A R : ℝ} {s : ℂ}
    (hA : 0 ≤ A) (hR : besselAffineFrameDiskCutoff A ≤ R) (hs : ‖s + (R : ℂ)‖ ≤ A) :
    ‖besselFramePerturbationRow first b (besselAffineFrameDiskPoint s R (besselAffineFrameEndpointTime start R)) -
      besselAffineFrameLeading first start b (besselAffineFrameDiskPoint s R (besselAffineFrameEndpointTime start R))‖ ≤
      (162 * Real.exp 2 * ‖besselSecondUnitConstant⁻¹‖) / Real.sqrt R := by
  have hh := bessel_affine_frame_endpoint_height start hA hR hs
  have hr := bessel_affine_frame_disk_strip hA hR hs (bessel_affine_frame_endpoint_time start R)
  have hx : |(besselAffineFrameDiskPoint s R (besselAffineFrameEndpointTime start R)).re| ≤ 2 :=
    abs_le.mpr ⟨hr.1, by linarith [hr.2]⟩
  have hRp := (bessel_affine_frame_cutoff_two_radius hA hR).1
  exact (bessel_affine_frame_actual_unit_rows first start b hx hh.2.2 hh.1).trans
    (bessel_affine_frame_unit_error_bound (Real.sqrt_pos.2 hRp) hx hh.2.2 hh.2.1)

theorem bessel_affine_frame_disk_endpoint_plane (first start : Bool) {A R : ℝ} {s : ℂ}
    (hA : 0 ≤ A) (hR : besselAffineFrameDiskCutoff A ≤ R) (hs : ‖s + (R : ℂ)‖ ≤ A) :
    let z := besselAffineFrameDiskPoint s R (besselAffineFrameEndpointTime start R)
    ‖((2 * Complex.I) * besselFramePerturbationRow first false z - besselFramePerturbationRow first true z) -
      ((if first then -Complex.exp (-z) else Complex.exp (-z)) +
        if start then 0 else 2 * Complex.I * Complex.exp z)‖ ≤
      (486 * Real.exp 2 * ‖besselSecondUnitConstant⁻¹‖) / Real.sqrt R := by
  dsimp only
  have hh := bessel_affine_frame_endpoint_height start hA hR hs
  have hr := bessel_affine_frame_disk_strip hA hR hs (bessel_affine_frame_endpoint_time start R)
  have hx : |(besselAffineFrameDiskPoint s R (besselAffineFrameEndpointTime start R)).re| ≤ 2 :=
    abs_le.mpr ⟨hr.1, by linarith [hr.2]⟩
  have hRp := (bessel_affine_frame_cutoff_two_radius hA hR).1
  have hb := bessel_affine_frame_actual_plane_error first start hx hh.2.2 hh.1
  have he := mul_le_mul_of_nonneg_left
    (bessel_affine_frame_unit_error_bound (Real.sqrt_pos.2 hRp) hx hh.2.2 hh.2.1) (by norm_num : (0 : ℝ) ≤ 3)
  exact hb.trans (by convert he using 1; ring)

end RWZ
