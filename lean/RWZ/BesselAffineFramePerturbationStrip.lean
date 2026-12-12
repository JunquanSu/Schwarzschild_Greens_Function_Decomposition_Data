import RWZ.BesselAffineFramePerturbation

/-! A derived actual frame constant on the WHOLE closed LHP strip.
The compact middle stays a fixed positive distance from zero. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

theorem bessel_affine_frame_high_rows (first b : Bool) {z : ℂ}
    (hx : |z.re| ≤ 2) (hy : 1 ≤ |z.im|) :
    ‖besselFramePerturbationRow first b z‖ ≤ besselFramePerturbationHighBound 2 := by
  have hP := bessel_bounds_scaled_regular_strip (z := -z) (by simpa using hy) (by simpa using hx)
  have hU := bessel_bounds_unit_recessive_strip (z := -z) (by simpa using hy) (by simpa using hx)
  change ‖besselMatchColumn false (-z)‖ ≤ _ ∧ ‖deriv (besselMatchColumn false) (-z)‖ ≤ _ at hP
  change ‖besselMatchColumn true (-z)‖ ≤ _ ∧ ‖deriv (besselMatchColumn true) (-z)‖ ≤ _ at hU
  have hUn : 0 ≤ ‖besselSecondUnitConstant⁻¹‖ * besselBoundsStripConstant true 2 := by
    unfold besselBoundsStripConstant
    positivity
  cases first <;> cases b
  · simp only [besselFramePerturbationRow, besselFramePerturbationColumn, Bool.false_eq_true, if_false,
      norm_mul, norm_neg, norm_I, one_mul]
    exact hP.1.trans (le_add_of_nonneg_right hUn)
  · apply (norm_sub_le _ _).trans
    simpa [besselFramePerturbationRow, besselFramePerturbationColumn, norm_mul,
      besselFramePerturbationHighBound] using add_le_add hP.1 hU.1
  · simp only [besselFramePerturbationRow, besselFramePerturbationFirst, Bool.false_eq_true,
      if_false, if_true, norm_mul, norm_I, one_mul]
    exact hP.2.trans (le_add_of_nonneg_right hUn)
  · apply (norm_add_le _ _).trans
    simpa [besselFramePerturbationRow, besselFramePerturbationFirst, norm_mul,
      besselFramePerturbationHighBound] using add_le_add hP.2 hU.2

theorem bessel_affine_frame_exists_bound : ∃ B : ℝ, 1 ≤ B ∧
    ∀ (first b : Bool) (z : ℂ), BesselAffineFrameStrip z → ‖besselFramePerturbationRow first b z‖ ≤ B := by
  let f := fun p : ℝ × ℝ => besselFramePerturbationPoint p.1 p.2
  let D := (Icc (1 / 2 : ℝ) 2) ×ˢ (Icc (-1 : ℝ) 1)
  have hf : Continuous f := by dsimp [f, besselFramePerturbationPoint]; fun_prop
  have hr (first b : Bool) : ContinuousOn (fun p => besselFramePerturbationRow first b (f p)) D := by
    intro p hp
    have ha : 0 < p.1 := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hp.1.1
    have hz := bessel_frame_perturbation_point_reflected_slit ha p.2
    cases first
    · have hc : ContinuousAt (besselFramePerturbationColumn b) (f p) :=
        (bessel_frame_perturbation_column_hasDerivAt b hz).continuousAt
      exact (hc.comp (show ContinuousAt f p from hf.continuousAt)).continuousWithinAt
    · have hc : ContinuousAt (besselFramePerturbationFirst b) (f p) :=
        (bessel_frame_perturbation_first_hasDerivAt b hz).continuousAt
      exact (hc.comp (show ContinuousAt f p from hf.continuousAt)).continuousWithinAt
  let g := fun p : ℝ × ℝ => ‖besselFramePerturbationRow false false (f p)‖ +
    ‖besselFramePerturbationRow true false (f p)‖ + ‖besselFramePerturbationRow false true (f p)‖ +
    ‖besselFramePerturbationRow true true (f p)‖
  have hg : ContinuousOn g D := (((hr false false).norm.add (hr true false).norm).add
    (hr false true).norm).add (hr true true).norm
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hg
  refine ⟨max 1 (max (besselFramePerturbationHighBound 2) K), le_max_left _ _, ?_⟩
  intro first b z hz
  have hx : |z.re| ≤ 2 := abs_le.mpr ⟨hz.1, by linarith [hz.2]⟩
  by_cases hy : 1 ≤ |z.im|
  · exact (bessel_affine_frame_high_rows first b hx hy).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · let p : ℝ × ℝ := (-z.re, z.im)
    have hp : p ∈ D := by
      refine ⟨⟨?_, ?_⟩, abs_le.mp (le_of_lt (lt_of_not_ge hy))⟩ <;> dsimp [p] <;> linarith [hz.1,hz.2]
    have heq : f p = z := by
      apply Complex.ext <;> simp [f, p, besselFramePerturbationPoint]
    have hb := hK ⟨p, hp, rfl⟩
    have hrow : ‖besselFramePerturbationRow first b (f p)‖ ≤ g p := by
      have h00 := norm_nonneg (besselFramePerturbationRow false false (f p))
      have h10 := norm_nonneg (besselFramePerturbationRow true false (f p))
      have h01 := norm_nonneg (besselFramePerturbationRow false true (f p))
      have h11 := norm_nonneg (besselFramePerturbationRow true true (f p))
      cases first <;> cases b <;> dsimp only [g] <;> linarith only [h00,h10,h01,h11]
    rw [heq] at hrow
    exact (hrow.trans hb).trans ((le_max_right _ _).trans (le_max_right _ _))

noncomputable def besselAffineFrameBound : ℝ := Classical.choose bessel_affine_frame_exists_bound

theorem bessel_affine_frame_bound_spec : 1 ≤ besselAffineFrameBound ∧
    ∀ (first b : Bool) (z : ℂ), BesselAffineFrameStrip z →
      ‖besselFramePerturbationRow first b z‖ ≤ besselAffineFrameBound :=
  Classical.choose_spec bessel_affine_frame_exists_bound

theorem bessel_affine_frame_operator_bounds {z : ℂ} (hz : BesselAffineFrameStrip z) :
    ‖besselFramePerturbationFrame z‖ ≤ 2 * besselAffineFrameBound ∧
      ‖besselFramePerturbationInverse z‖ ≤ besselAffineFrameBound := by
  have h := bessel_affine_frame_bound_spec
  have hB : 0 ≤ besselAffineFrameBound := (by norm_num : (0 : ℝ) ≤ 1).trans h.1
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) hB)
    intro v
    rw [bessel_frame_perturbation_frame_apply, Prod.norm_def]
    have hrow (first : Bool) : ‖besselFramePerturbationRow first false z * v.1 +
        besselFramePerturbationRow first true z * v.2‖ ≤ 2 * besselAffineFrameBound * ‖v‖ := by
      apply (norm_add_le _ _).trans
      rw [norm_mul, norm_mul]
      have hp := mul_le_mul (h.2 first false z hz) (norm_fst_le v) (norm_nonneg _) hB
      have hu := mul_le_mul (h.2 first true z hz) (norm_snd_le v) (norm_nonneg _) hB
      nlinarith only [hp,hu]
    exact max_le (hrow false) (hrow true)
  · apply ContinuousLinearMap.opNorm_le_bound _ hB
    intro v
    rw [bessel_frame_perturbation_inverse_apply, Prod.norm_def]
    have hrow (b : Bool) : ‖(besselFramePerturbationRow true b z * v.1 -
        besselFramePerturbationRow false b z * v.2) / 2‖ ≤ besselAffineFrameBound * ‖v‖ := by
      rw [norm_div]
      norm_num only [norm_ofNat]
      have hp := mul_le_mul (h.2 true b z hz) (norm_fst_le v) (norm_nonneg _) hB
      have hu := mul_le_mul (h.2 false b z hz) (norm_snd_le v) (norm_nonneg _) hB
      have hn := norm_sub_le (besselFramePerturbationRow true b z * v.1) (besselFramePerturbationRow false b z * v.2)
      rw [norm_mul, norm_mul] at hn
      linarith only [hp,hu,hn]
    apply max_le
    · have hh := hrow true
      simp only [besselFramePerturbationRow, Bool.false_eq_true, if_false, if_true] at hh
      have heq : (besselFramePerturbationColumn true z * v.2 - besselFramePerturbationFirst true z * v.1) / 2 =
          -((besselFramePerturbationFirst true z * v.1 - besselFramePerturbationColumn true z * v.2) / 2) := by ring
      simpa only [heq, norm_neg] using hh
    · exact hrow false

end RWZ
