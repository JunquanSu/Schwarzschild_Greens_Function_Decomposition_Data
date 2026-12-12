import RWZ.RightOuterCircleGlobal

namespace RWZ.RightOuterCircle
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour
open SpectralContourRefinement.RightMixed SpectralContourRefinement.RightOriginShape
open scoped Topology Interval

theorem known_constant_outer_orientation :
    outerUpperBank (fun _ : ℂ=>(1:ℂ)) 1 1+
      outerUpperBank (fun _ : ℂ=>(1:ℂ)) (-1) 1= -2 := by
  norm_num [outerUpperBank,hEdge,vEdge]
  ring

theorem known_actual_joint_polar :
    Tendsto (fun q : ℕ×ℝ=>circularCommonFinite .polar 3 (by decide) 3 3 4 q.2 (goodRadius q.1))
      (atTop ×ˢ 𝓝[>] (0:ℝ)) (𝓝 (RetardedInverseTime.timeKernel .polar 3 (by decide) 3 4 3)) :=
  (actual_right_regionII_inverse .polar 3 (by decide) 1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.1

theorem known_actual_ordinary_axial :
    Tendsto (circularCommonInfinite .axial 2 (by decide) 2 2 3) (𝓝[>] (0:ℝ))
      (𝓝 (RetardedInverseTime.timeKernel .axial 2 (by decide) 2 3 2)) :=
  (actual_right_regionII_inverse .axial 2 (by decide) 1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2

end RWZ.RightOuterCircle
