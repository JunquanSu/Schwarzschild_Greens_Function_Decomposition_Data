import RWZ.SpectralContourCompletionCornerCurve
import RWZ.SpectralContourCompletionPoleBoxFTC

namespace RWZ.SpectralContourCompletion
open Real Set Filter Metric Complex MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

noncomputable def cornerArcIntegral (f : ℂ→ℂ) (σ η R : ℝ) : ℂ :=
  ∫θ in (0:ℝ)..(Real.pi/2),cornerArcDerivative σ η R θ•f (cornerArc σ η R θ)
noncomputable def cornerPathIntegral (f : ℂ→ℂ) (σ η R : ℝ) : ℂ :=
  I*(∫y in (0:ℝ)..(η*R),f (point 1 (σ*R) y))+
    (∫x in (σ*R)..(0:ℝ),f (point 1 x (η*R)))

/-- Literal quarter-circle and two Cartesian edges have the same
primitive endpoints in their DERIVED corner-star neighborhood. Both
Jacobians and their orientation are retained. -/
theorem corner_arc_path_equality {f : ℂ→ℂ} {σ η R : ℝ}
    (hσ : σ=1 ∨ σ= -1) (hη : η=1 ∨ η= -1) (hR : 0≤R)
    (ha : AnalyticOnNhd ℂ f (outerCorner σ η R)) :
    IntervalIntegrable (fun θ=>cornerArcDerivative σ η R θ•f (cornerArc σ η R θ)) volume 0 (Real.pi/2) ∧
      IntervalIntegrable (fun y=>f (point 1 (σ*R) y)) volume 0 (η*R) ∧
      IntervalIntegrable (fun x=>f (point 1 x (η*R))) volume (σ*R) 0 ∧
      cornerArcIntegral f σ η R=cornerPathIntegral f σ η R := by
  have haC := corner_curve_FTC hσ hη ha (cornerArc σ η R) (cornerArcDerivative σ η R)
    (by unfold cornerArc;fun_prop) (by unfold cornerArcDerivative;fun_prop)
    (corner_arc_derivative σ η R) 0 (Real.pi/2) (by
      intro θ hθ
      rw [uIcc_of_le (by positivity : (0:ℝ)≤Real.pi/2)] at hθ
      exact corner_arc_mem hσ hη hR hθ)
  have hV (y : ℝ) (hy : y∈uIcc 0 (η*R)) : point 1 (σ*R) y∈outerCorner σ η R := by
    simpa only [point,one_mul] using corner_vertical_mem hσ hη hR hy
  have hH (x : ℝ) (hx : x∈uIcc (σ*R) 0) : point 1 x (η*R)∈outerCorner σ η R := by
    simpa only [point,one_mul] using corner_horizontal_mem hσ hη hR hx
  have hCV : ContinuousOn (fun y=>f (point 1 (σ*R) y)) (uIcc 0 (η*R)) := by
    intro y hy
    exact ((ha _ (hV y hy)).continuousAt.comp (by unfold point;fun_prop : ContinuousAt (fun v : ℝ=>point 1 (σ*R) v) y)).continuousWithinAt
  have hCH : ContinuousOn (fun x=>f (point 1 x (η*R))) (uIcc (σ*R) 0) := by
    intro x hx
    have hg : ContinuousAt (fun v : ℝ=>point 1 v (η*R)) x := by unfold point;fun_prop
    have hh : ContinuousAt (fun v : ℝ=>f (point 1 v (η*R))) x :=
      (ha _ (hH x hx)).continuousAt.comp (f:=fun v : ℝ=>point 1 v (η*R)) (x:=x) hg
    exact hh.continuousWithinAt
  have hVE := vertical_primitive_integral f (cornerPrimitive f σ η R) 0 (η*R) (σ*R) hCV
    (fun y hy=>corner_primitive_derivative hσ hη ha _ (hV y hy))
  have hHE := horizontal_primitive_integral f (cornerPrimitive f σ η R) (σ*R) 0 (η*R) hCH
    (fun x hx=>corner_primitive_derivative hσ hη ha _ (hH x hx))
  refine ⟨haC.1,hCV.intervalIntegrable,hCH.intervalIntegrable,?_⟩
  unfold cornerArcIntegral cornerPathIntegral
  rw [haC.2,hVE,hHE]
  simp only [cornerArc,Real.cos_zero,Real.sin_zero,Real.cos_pi_div_two,Real.sin_pi_div_two,
    mul_zero,mul_one,Complex.ofReal_zero,zero_mul,zero_add,add_zero,point,one_mul]
  ring

end RWZ.SpectralContourCompletion
