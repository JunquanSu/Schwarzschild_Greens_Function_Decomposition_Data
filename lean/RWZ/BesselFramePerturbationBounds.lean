import RWZ.BesselFramePerturbation

/-! Actual whole-collar two-row bounds. The low finite segment is compact
and disjoint from zero; the infinite high tails use the proved strip bounds.
No frame bound is supplied by a caller. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

noncomputable def besselFramePerturbationRow (first b : Bool) (z : ℂ) : ℂ :=
  if first then besselFramePerturbationFirst b z else besselFramePerturbationColumn b z

theorem bessel_frame_perturbation_path_column_derivative (b : Bool) {a : ℝ}
    (ha : 0 < a) (t : ℝ) :
    HasDerivAt (fun u => besselFramePerturbationColumn b (besselFramePerturbationPoint a u))
      (besselFramePerturbationFirst b (besselFramePerturbationPoint a t) * Complex.I) t := by
  have hd := ((hasDerivAt_id (t : ℂ)).const_mul Complex.I).const_add (-(a : ℂ))
  simpa only [Function.comp_apply, besselFramePerturbationPoint, mul_one] using
    ((bessel_frame_perturbation_column_hasDerivAt b
      (bessel_frame_perturbation_point_reflected_slit ha t)).comp (t : ℂ) hd).comp_ofReal

theorem bessel_frame_perturbation_path_first_derivative (b : Bool) {a : ℝ}
    (ha : 0 < a) (t : ℝ) :
    HasDerivAt (fun u => besselFramePerturbationFirst b (besselFramePerturbationPoint a u))
      (((1 + 3 / (4 * besselFramePerturbationPoint a t ^ 2)) *
        besselFramePerturbationColumn b (besselFramePerturbationPoint a t)) * Complex.I) t := by
  have hd := ((hasDerivAt_id (t : ℂ)).const_mul Complex.I).const_add (-(a : ℂ))
  simpa only [Function.comp_apply, besselFramePerturbationPoint, mul_one] using
    ((bessel_frame_perturbation_first_hasDerivAt b
      (bessel_frame_perturbation_point_reflected_slit ha t)).comp (t : ℂ) hd).comp_ofReal

theorem bessel_frame_perturbation_row_continuous (first b : Bool) {a : ℝ} (ha : 0 < a) :
    Continuous (fun t => besselFramePerturbationRow first b (besselFramePerturbationPoint a t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  cases first
  · exact (bessel_frame_perturbation_path_column_derivative b ha t).continuousAt
  · exact (bessel_frame_perturbation_path_first_derivative b ha t).continuousAt

noncomputable def besselFramePerturbationHighBound (a : ℝ) : ℝ :=
  ‖2 * besselSecondUnitConstant‖ * besselBoundsStripConstant false a +
    ‖besselSecondUnitConstant⁻¹‖ * besselBoundsStripConstant true a

theorem bessel_frame_perturbation_high_rows (first b : Bool) {a t : ℝ}
    (ha : 0 < a) (ht : 1 ≤ |t|) :
    ‖besselFramePerturbationRow first b (besselFramePerturbationPoint a t)‖ ≤
      besselFramePerturbationHighBound a := by
  have hy : 1 ≤ |(-besselFramePerturbationPoint a t).im| := by
    simpa [besselFramePerturbationPoint] using ht
  have hx : |(-besselFramePerturbationPoint a t).re| ≤ a := by
    simp [besselFramePerturbationPoint, abs_of_pos ha]
  have hP := bessel_bounds_scaled_regular_strip hy hx
  have hU := bessel_bounds_unit_recessive_strip hy hx
  change ‖besselMatchColumn false (-besselFramePerturbationPoint a t)‖ ≤ _ ∧
    ‖deriv (besselMatchColumn false) (-besselFramePerturbationPoint a t)‖ ≤ _ at hP
  change ‖besselMatchColumn true (-besselFramePerturbationPoint a t)‖ ≤ _ ∧
    ‖deriv (besselMatchColumn true) (-besselFramePerturbationPoint a t)‖ ≤ _ at hU
  have hUn : 0 ≤ ‖besselSecondUnitConstant⁻¹‖ * besselBoundsStripConstant true a := by
    unfold besselBoundsStripConstant
    positivity
  cases first <;> cases b
  · simp only [besselFramePerturbationRow, besselFramePerturbationColumn, Bool.false_eq_true, if_false,
      norm_mul, norm_neg, norm_I, one_mul]
    exact hP.1.trans (le_add_of_nonneg_right hUn)
  · apply (norm_sub_le _ _).trans
    simpa [besselFramePerturbationRow, besselFramePerturbationColumn, norm_mul, besselFramePerturbationHighBound] using
      add_le_add hP.1 hU.1
  · simp only [besselFramePerturbationRow, besselFramePerturbationFirst, Bool.false_eq_true, if_false,
      if_true, norm_mul, norm_I, one_mul]
    exact hP.2.trans (le_add_of_nonneg_right hUn)
  · apply (norm_add_le _ _).trans
    simpa [besselFramePerturbationRow, besselFramePerturbationFirst, norm_mul, besselFramePerturbationHighBound] using
      add_le_add hP.2 hU.2

theorem bessel_frame_perturbation_exists_bound {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (first b : Bool) t,
      ‖besselFramePerturbationRow first b (besselFramePerturbationPoint a t)‖ ≤ B := by
  let g := fun t =>
    ‖besselFramePerturbationRow false false (besselFramePerturbationPoint a t)‖ +
    ‖besselFramePerturbationRow true false (besselFramePerturbationPoint a t)‖ +
    ‖besselFramePerturbationRow false true (besselFramePerturbationPoint a t)‖ +
    ‖besselFramePerturbationRow true true (besselFramePerturbationPoint a t)‖
  have hg : Continuous g := by
    exact (((bessel_frame_perturbation_row_continuous false false ha).norm.add
      (bessel_frame_perturbation_row_continuous true false ha).norm).add
      (bessel_frame_perturbation_row_continuous false true ha).norm).add
      (bessel_frame_perturbation_row_continuous true true ha).norm
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).bddAbove_image hg.continuousOn
  refine ⟨max 1 (max (besselFramePerturbationHighBound a) K), le_max_left _ _, ?_⟩
  intro first b t
  by_cases ht : 1 ≤ |t|
  · exact (bessel_frame_perturbation_high_rows first b ha ht).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · have ht' : t ∈ Icc (-1 : ℝ) 1 := abs_le.mp (le_of_lt (lt_of_not_ge ht))
    have hb := hK ⟨t, ht', rfl⟩
    have hrow : ‖besselFramePerturbationRow first b (besselFramePerturbationPoint a t)‖ ≤ g t := by
      have h00 := norm_nonneg (besselFramePerturbationRow false false (besselFramePerturbationPoint a t))
      have h10 := norm_nonneg (besselFramePerturbationRow true false (besselFramePerturbationPoint a t))
      have h01 := norm_nonneg (besselFramePerturbationRow false true (besselFramePerturbationPoint a t))
      have h11 := norm_nonneg (besselFramePerturbationRow true true (besselFramePerturbationPoint a t))
      cases first <;> cases b <;> dsimp only [g] <;> linarith only [h00,h10,h01,h11]
    exact (hrow.trans hb).trans ((le_max_right _ _).trans (le_max_right _ _))

noncomputable def besselFramePerturbationBound (a : ℝ) : ℝ :=
  if h : 0 < a then Classical.choose (bessel_frame_perturbation_exists_bound h) else 1

theorem bessel_frame_perturbation_bound_spec {a : ℝ} (ha : 0 < a) :
    1 ≤ besselFramePerturbationBound a ∧ ∀ (first b : Bool) t,
      ‖besselFramePerturbationRow first b (besselFramePerturbationPoint a t)‖ ≤ besselFramePerturbationBound a := by
  rw [besselFramePerturbationBound, dif_pos ha]
  exact Classical.choose_spec (bessel_frame_perturbation_exists_bound ha)

end RWZ
