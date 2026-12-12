import RWZ.SpectralContourRefinementRightMixedGlobalOrdinary

namespace RWZ.SpectralContourRefinement.RightMixed
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

theorem known_strict_mixed_window : |(2:ℝ)-3|<(2:ℝ) ∧ (2:ℝ)<2+3 := by norm_num

theorem known_actual_joint_axial :
    Tendsto (fun q : ℕ×ℝ=>commonFinite .axial 2 (by decide) 2 2 3 q.2 (goodRadius q.1))
      (atTop ×ˢ 𝓝[>] (0:ℝ)) (𝓝 (RetardedInverseTime.timeKernel .axial 2 (by decide) 2 3 2)) :=
  actual_right_mixed_common_epsilon_inverse .axial 2 (by decide) 1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem known_actual_ordinary_polar :
    Tendsto (commonInfinite .polar 3 (by decide) 3 3 4) (𝓝[>] (0:ℝ))
      (𝓝 (RetardedInverseTime.timeKernel .polar 3 (by decide) 3 4 3)) :=
  (actual_right_mixed_ordinary_common_epsilon_inverse .polar 3 (by decide) 1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

end RWZ.SpectralContourRefinement.RightMixed
