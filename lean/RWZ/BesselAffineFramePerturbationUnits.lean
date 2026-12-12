import RWZ.BesselAffineFramePerturbation

/-! Actual finite unit connection for BOTH lifted rows. The leading plane
coordinates follow from actual I/K unit estimates and derivative phases,
not from W alone. No physical endpoint or horizon identification is assumed. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

noncomputable def besselAffineFrameMinus (b : Bool) : ℂ := if b then 1 else -Complex.I
noncomputable def besselAffineFramePlus (start b : Bool) : ℂ :=
  if b then -besselUnitConnectionPhase start - Complex.I else Complex.I * besselUnitConnectionPhase start
noncomputable def besselAffineFrameLeading (first start b : Bool) (z : ℂ) : ℂ :=
  besselAffineFrameMinus b * (if first then -Complex.exp (-z) else Complex.exp (-z)) +
    besselAffineFramePlus start b * Complex.exp z

noncomputable def besselAffineFrameKError (w : ℂ) : ℝ :=
  Real.exp (-w.re) * ‖besselSecondUnitConstant⁻¹‖ *
    (12 / ((1 / 2 : ℝ) * ‖w‖ ^ 2) + 3 / ‖w‖)
noncomputable def besselAffineFrameUnitError (z : ℂ) : ℝ :=
  besselUnitConnectionStripError 2 |z.im| + besselAffineFrameKError (-z)

theorem bessel_affine_frame_actual_unit_rows (first start b : Bool) {z : ℂ}
    (hx : |z.re| ≤ 2) (hy : 2 ≤ |z.im|) (hz : BesselUnitConnectionHalf start (-z)) :
    ‖besselFramePerturbationRow first b z - besselAffineFrameLeading first start b z‖ ≤
      besselAffineFrameUnitError z := by
  have hs := (bessel_unit_connection_half_slit start hz).1
  have hP := bessel_unit_connection_strip_rows start (z := -z) (by simpa using hx)
    (by simpa using hy) hz
  have hsector : (1 / 2 : ℝ) * ‖-z‖ ≤ |(-z).im| :=
    bessel_unit_connection_strip_sector (by simpa using hx) (by simpa using hy)
  have hK := bessel_unit_connection_K_rows (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hs (Or.inr hsector)
  have hkn : 0 ≤ besselAffineFrameKError (-z) := by
    unfold besselAffineFrameKError
    positivity
  have hpn : 0 ≤ besselUnitConnectionStripError 2 |z.im| := by
    unfold besselUnitConnectionStripError
    positivity
  let rp := if first then deriv (besselMatchColumn false) (-z) else besselMatchColumn false (-z)
  let ru := if first then deriv (besselMatchColumn true) (-z) else besselMatchColumn true (-z)
  let lp := if first then besselUnitConnectionLeadingDeriv start (-z) else besselUnitConnectionLeading start (-z)
  let lu := if first then -Complex.exp z else Complex.exp z
  have hp : ‖rp - lp‖ ≤ besselUnitConnectionStripError 2 |z.im| := by
    cases first
    · simpa [rp, lp, besselMatchColumn] using hP.1
    · simpa [rp, lp, besselMatchColumn] using hP.2
  have hk : ‖ru - lu‖ ≤ besselAffineFrameKError (-z) := by
    cases first
    · have hdom : Real.exp (-(-z).re) * (‖besselSecondUnitConstant⁻¹‖ * (3 / ‖-z‖)) ≤
          besselAffineFrameKError (-z) := by
        unfold besselAffineFrameKError
        have hh : 0 ≤ Real.exp (-(-z).re) * ‖besselSecondUnitConstant⁻¹‖ *
            (12 / ((1 / 2 : ℝ) * ‖-z‖ ^ 2)) := by positivity
        nlinarith only [hh]
      simpa [ru, lu, besselMatchColumn] using hK.1.trans hdom
    · simpa [ru, lu, besselMatchColumn, besselAffineFrameKError, mul_assoc] using hK.2
  cases b
  · have heq : besselFramePerturbationRow first false z - besselAffineFrameLeading first start false z =
        (if first then Complex.I else -Complex.I) * (rp - lp) := by
      cases first <;> simp only [besselFramePerturbationRow, besselFramePerturbationColumn,
        besselFramePerturbationFirst, besselAffineFrameLeading, besselAffineFrameMinus,
        besselAffineFramePlus, Bool.false_eq_true, if_false, if_true, rp, lp,
        besselUnitConnectionLeading, besselUnitConnectionLeadingDeriv, neg_neg] <;> ring
    rw [heq, norm_mul]
    have hn : ‖if first then Complex.I else -Complex.I‖ = 1 := by cases first <;> simp
    rw [hn, one_mul]
    exact hp.trans (le_add_of_nonneg_right hkn)
  · have heq : besselFramePerturbationRow first true z - besselAffineFrameLeading first start true z =
        (if first then (-1 : ℂ) else 1) * (rp - lp) +
          (if first then Complex.I else -Complex.I) * (ru - lu) := by
      cases first <;> simp only [besselFramePerturbationRow, besselFramePerturbationColumn,
        besselFramePerturbationFirst, besselAffineFrameLeading, besselAffineFrameMinus,
        besselAffineFramePlus, Bool.false_eq_true, if_false, if_true, rp, ru, lp, lu,
        besselUnitConnectionLeading, besselUnitConnectionLeadingDeriv, neg_neg] <;> ring
    rw [heq]
    have hn1 : ‖if first then (-1 : ℂ) else 1‖ = 1 := by cases first <;> simp
    have hn2 : ‖if first then Complex.I else -Complex.I‖ = 1 := by cases first <;> simp
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, hn1, hn2, one_mul, one_mul]
    exact add_le_add hp hk

theorem bessel_affine_frame_start_plane (first : Bool) (z : ℂ) :
    (2 * Complex.I) * besselAffineFrameLeading first true false z -
      besselAffineFrameLeading first true true z =
      if first then -Complex.exp (-z) else Complex.exp (-z) := by
  cases first <;> norm_num [besselAffineFrameLeading, besselAffineFrameMinus,
    besselAffineFramePlus, besselUnitConnectionPhase, mul_assoc] <;>
    ring_nf <;> rw [Complex.I_sq] <;> ring

theorem bessel_affine_frame_end_plane (first : Bool) (z : ℂ) :
    (2 * Complex.I) * besselAffineFrameLeading first false false z -
      besselAffineFrameLeading first false true z =
      (if first then -Complex.exp (-z) else Complex.exp (-z)) + 2 * Complex.I * Complex.exp z := by
  cases first <;> norm_num [besselAffineFrameLeading, besselAffineFrameMinus,
    besselAffineFramePlus, besselUnitConnectionPhase, mul_assoc] <;>
    ring_nf <;> rw [Complex.I_sq] <;> ring

theorem bessel_affine_frame_actual_plane_error (first start : Bool) {z : ℂ}
    (hx : |z.re| ≤ 2) (hy : 2 ≤ |z.im|) (hz : BesselUnitConnectionHalf start (-z)) :
    ‖((2 * Complex.I) * besselFramePerturbationRow first false z - besselFramePerturbationRow first true z) -
      ((if first then -Complex.exp (-z) else Complex.exp (-z)) +
        if start then 0 else 2 * Complex.I * Complex.exp z)‖ ≤ 3 * besselAffineFrameUnitError z := by
  have hp := bessel_affine_frame_actual_unit_rows first start false hx hy hz
  have hu := bessel_affine_frame_actual_unit_rows first start true hx hy hz
  have hl : (2 * Complex.I) * besselAffineFrameLeading first start false z -
      besselAffineFrameLeading first start true z =
      (if first then -Complex.exp (-z) else Complex.exp (-z)) +
        if start then 0 else 2 * Complex.I * Complex.exp z := by
    cases start
    · exact bessel_affine_frame_end_plane first z
    · simpa using bessel_affine_frame_start_plane first z
  rw [← hl]
  have heq : ((2 * Complex.I) * besselFramePerturbationRow first false z - besselFramePerturbationRow first true z) -
      ((2 * Complex.I) * besselAffineFrameLeading first start false z - besselAffineFrameLeading first start true z) =
      (2 * Complex.I) * (besselFramePerturbationRow first false z - besselAffineFrameLeading first start false z) -
        (besselFramePerturbationRow first true z - besselAffineFrameLeading first start true z) := by ring
  rw [heq]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  norm_num only [norm_mul, norm_ofNat, norm_I]
  nlinarith only [hp, hu]

end RWZ
