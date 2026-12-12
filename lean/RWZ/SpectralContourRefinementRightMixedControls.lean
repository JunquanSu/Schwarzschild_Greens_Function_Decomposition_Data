import RWZ.SpectralContourRefinementRightMixedFinite

namespace RWZ.SpectralContourRefinement.RightMixed
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

theorem known_left_real_piece_orientation : realBank (fun _ : ℂ=>(1:ℂ)) (-1) 1 2=1 := by
  norm_num [realBank,hEdge,intervalIntegral.integral_const]

theorem known_axis_jacobian : I*(-I)=(1:ℂ) := by simp

theorem known_mixed_finite_solve (a b c d : ℂ) (h : a+b+c+I*d=0) :
    -(b+I*d)=a+c := by linear_combination -h

end RWZ.SpectralContourRefinement.RightMixed
