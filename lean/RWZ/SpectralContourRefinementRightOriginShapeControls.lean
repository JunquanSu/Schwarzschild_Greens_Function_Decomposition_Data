import RWZ.SpectralContourRefinementRightOriginShapeGlobal

namespace RWZ.SpectralContourRefinement.RightOriginShape
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

theorem known_circle_scalar_orientation :
    -(1:ℂ)*quarterIntegral (fun _ : ℂ=>(1:ℂ)) 1 1 1=1-I := by
  have h:=quarter_rectangle (f:=fun _ : ℂ=>(1:ℂ)) (σ:=1) (η:=1) (ε:=1)
    (Or.inl rfl) (Or.inl rfl) (by norm_num) continuousOn_const analyticOnNhd_const
  simpa [hEdge] using h

theorem known_actual_circular_joint_axial :
    Tendsto (fun q : ℕ×ℝ=>circularCommonFinite .axial 2 (by decide) 2 2 3 q.2 (goodRadius q.1))
      (atTop ×ˢ 𝓝[>] (0:ℝ)) (𝓝 (RetardedInverseTime.timeKernel .axial 2 (by decide) 2 3 2)) :=
  (actual_right_regionII_inverse .axial 2 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

theorem known_actual_circular_ordinary_polar :
    Tendsto (circularCommonInfinite .polar 3 (by decide) 3 3 4) (𝓝[>] (0:ℝ))
      (𝓝 (RetardedInverseTime.timeKernel .polar 3 (by decide) 3 4 3)) :=
  (actual_right_regionII_inverse .polar 3 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2

end RWZ.SpectralContourRefinement.RightOriginShape
