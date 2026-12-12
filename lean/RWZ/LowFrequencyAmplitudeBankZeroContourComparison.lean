import RWZ.LowFrequencyAmplitudeBankZeroContourCoordinate
import RWZ.LowFrequencyBranchFirstClosedSegment

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

/-- A norm-safe RHP chord proves a single primitive comparison
throughout the closed right strip. No separate bank infinity constants,
arc-decay or contour-exactness premise is supplied by the caller. -/
theorem low_frequency_amplitude_zero_contour_primitive_comparison (ell : ℕ) (hell : 2≤ell)
    {a : ℂ} (ha : 0<a.re) {δ : ℝ} (hδ : 0<δ) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g {Z:ℂ | 0<Z.re})
    (hb : ∃ R D : ℝ,0<R ∧ 0<D ∧ ∀ Z : ℂ,δ≤Z.re → R≤‖Z‖ →
      ‖g Z‖≤D*lowFrequencyAmplitudeZeroContourLogWeight Z) :
    ∃ R C : ℝ,0<R ∧ 0<C ∧ ∀ w : ℂ,δ≤w.re → R≤‖w‖ →
      ‖lowFrequencyAmplitudeZeroContourPrimitive ell a g w-
        lowFrequencyAmplitudeZeroContourPrimitive ell a g (‖w‖:ℂ)‖≤
          C*lowFrequencyAmplitudeZeroContourLogWeight w/‖w‖ := by
  obtain ⟨R,C,hR,hC,hbound⟩ := low_frequency_amplitude_zero_contour_coordinate_bound ell hell ha hδ hg hb
  refine ⟨2*R,8*C,by linarith,by positivity,fun w hw hn => ?_⟩
  have hr : 0<‖w‖ := (by linarith : (0:ℝ)<2*R).trans_le hn
  have hs : segment ℝ (‖w‖:ℂ) w⊆{Z:ℂ | δ≤Z.re} :=
    (convex_halfSpace_re_ge δ).segment_subset (by simpa using hw.trans (Complex.re_le_norm w)) hw
  have hf (z : ℂ) (hz : z∈segment ℝ (‖w‖:ℂ) w) :
      ‖lowFrequencyAmplitudeZeroContourDensity ell a g z‖≤
        4*C*lowFrequencyAmplitudeZeroContourLogWeight w/‖w‖^2 := by
    obtain ⟨hzr,hzlo,hzhi⟩ := LowFrequencyBranchFirst.FreePath.actual_radial_segment_geometry (hδ.trans_le hw) hz
    have hH : lowFrequencyAmplitudeZeroContourLogWeight z≤lowFrequencyAmplitudeZeroContourLogWeight w := by
      exact add_le_add_left (Real.log_le_log (by positivity) (by linarith)) 1
    calc
      _ ≤ C*lowFrequencyAmplitudeZeroContourLogWeight z/‖z‖^2 := hbound z (hs hz) (by linarith)
      _ ≤ C*lowFrequencyAmplitudeZeroContourLogWeight w/(‖w‖/2)^2 := div_le_div₀
        (by have h := low_frequency_amplitude_zero_contour_log_weight_one z;exact mul_nonneg hC.le (by linarith))
        (mul_le_mul_of_nonneg_left hH hC.le) (by positivity)
        (pow_le_pow_left₀ (by positivity) hzlo 2)
      _ = _ := by field_simp;ring
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (low_frequency_amplitude_zero_contour_primitive_derivative ell hell a hg
      (hδ.trans_le (hs hz))).hasDerivWithinAt) hf (convex_segment (‖w‖:ℂ) w)
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have hd : ‖w-(‖w‖:ℂ)‖≤2*‖w‖ := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg w),two_mul] using norm_sub_le w (‖w‖:ℂ)
  exact hh.trans ((mul_le_mul_of_nonneg_left hd (by
    have h := low_frequency_amplitude_zero_contour_log_weight_one w;positivity)).trans_eq
      (by field_simp [hr.ne'];ring))

end RWZ
