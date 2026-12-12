import RWZ.MixedRealAxisLimit

namespace RWZ.MixedRealAxis
open Set Filter Complex MeasureTheory SpectralContourCompletion
open scoped Topology Interval

theorem actual_full_origin_not_nonzero_contact (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) :
    ¬Tendsto (upperOriginArc p ell hell T X Y) (𝓝[>] (0:ℝ)) (𝓝 I) := by
  intro h
  have he := tendsto_nhds_unique (actual_upper_origin_arc_vanishes p ell hell T X Y) h
  norm_num [Complex.ext_iff] at he

theorem actual_joint_inverse_known_RegionII (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    Tendsto (fun q : ℕ×ℝ=> (1/(2*Real.pi:ℂ))*
      realOutside p ell hell 2 3 2 q.2 (goodRadius q.1))
      (atTop ×ˢ 𝓝[>] (0:ℝ)) (𝓝 (RetardedInverseTime.timeKernel p ell hell 3 2 2)) :=
  actual_punctured_real_inverse_joint p ell hell 1 (by norm_num) 2 3 2 (by norm_num)

theorem actual_joint_inverse_known_cross_side (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    Tendsto (fun q : ℕ×ℝ=> (1/(2*Real.pi:ℂ))*
      realOutside p ell hell 4 (-1) 2 q.2 (goodRadius q.1))
      (atTop ×ˢ 𝓝[>] (0:ℝ)) (𝓝 (RetardedInverseTime.timeKernel p ell hell (-1) 2 4)) :=
  actual_punctured_real_inverse_joint p ell hell 1 (by norm_num) 4 (-1) 2 (by norm_num)

theorem exact_inverse_normalization : (1/(2*Real.pi:ℂ))*(2*Real.pi:ℂ)=1 := by
  exact one_div_mul_cancel (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))

theorem wrong_inverse_normalization_rejected : (1/(2*Real.pi:ℂ))*(2*Real.pi:ℂ)≠2 := by
  rw [exact_inverse_normalization]
  norm_num

end RWZ.MixedRealAxis
