import RWZ.SpectralAxisBlockRegular

namespace RWZ.SpectralAxisBlock
open Set Complex MeasureTheory ActualFiniteSpectralContour SpectralContourCompletion
open scoped Interval

/-- Joining the six OUTER edges integrates no singular axis leg. -/
theorem shells_same_function {f : ℂ→ℂ} {w b t : ℝ}
    (hr : RightIntegrable f w b t) (hl : LeftIntegrable f w b t) :
    rightOpen f w b t+leftOpen f w b t=rectangleBoundary f (-w) w b t := by
  have hb := intervalIntegral.integral_add_adjacent_intervals hl.1 hr.1
  have ht := intervalIntegral.integral_add_adjacent_intervals hl.2.1 hr.2.1
  unfold rightOpen leftOpen rectangleBoundary
  linear_combination hb-ht

/-- A common simple pole gives ONE full residue across the two physical
half-bank shells. There is no factor-two or omitted pole term. -/
theorem common_principal_shells (a β : ℂ) (ha : a.re=0) {w b t : ℝ}
    (hw : 0<w) (hb : b<a.im) (ht : a.im<t) :
    RightIntegrable (fun z=>β*(z-a)⁻¹) w b t ∧
      LeftIntegrable (fun z=>β*(z-a)⁻¹) w b t ∧
      rightOpen (fun z=>β*(z-a)⁻¹) w b t+leftOpen (fun z=>β*(z-a)⁻¹) w b t=
        (2*Real.pi:ℂ)*I*β := by
  have hB : Continuous (fun x : ℝ=>β*(point 1 x b-a)⁻¹) :=
    continuous_const.mul (horizontal_inverse_continuous a hb.ne)
  have hT : Continuous (fun x : ℝ=>β*(point 1 x t-a)⁻¹) :=
    continuous_const.mul (horizontal_inverse_continuous a ht.ne')
  have hR : Continuous (fun y : ℝ=>β*(point 1 w y-a)⁻¹) :=
    continuous_const.mul (vertical_inverse_continuous a (x:=w) (by rw [ha];exact hw.ne'))
  have hL : Continuous (fun y : ℝ=>β*(point 1 (-w) y-a)⁻¹) :=
    continuous_const.mul (vertical_inverse_continuous a (x:=-w) (by rw [ha];linarith))
  have hiR : RightIntegrable (fun z=>β*(z-a)⁻¹) w b t :=
    ⟨hB.continuousOn.intervalIntegrable,hT.continuousOn.intervalIntegrable,hR.continuousOn.intervalIntegrable⟩
  have hiL : LeftIntegrable (fun z=>β*(z-a)⁻¹) w b t :=
    ⟨hB.continuousOn.intervalIntegrable,hT.continuousOn.intervalIntegrable,hL.continuousOn.intervalIntegrable⟩
  refine ⟨hiR,hiL,?_⟩
  rw [shells_same_function hiR hiL,rectangle_boundary_const_mul,
    (rectangle_inverse a (by rw [ha];linarith) (by rw [ha];exact hw) hb ht).2]
  ring

/-- Exact two-half-bank restoration for analytic regular parts and a
common simple pole. Physical identification is a separate consumer. -/
theorem regular_pair_with_common_pole (Hp Hm : ℂ→ℂ) (a β : ℂ) (ha : a.re=0)
    {w b t : ℝ} (hw : 0<w) (hb : b<a.im) (ht : a.im<t)
    (hHp : AnalyticOnNhd ℂ Hp (uIcc 0 w ×ℂ uIcc b t))
    (hHm : AnalyticOnNhd ℂ Hm (uIcc (-w) 0 ×ℂ uIcc b t)) :
    RightIntegrable (fun z=>Hp z+β*(z-a)⁻¹) w b t ∧
      LeftIntegrable (fun z=>Hm z+β*(z-a)⁻¹) w b t ∧
      IntervalIntegrable (fun y=>Hp (point 1 0 y)-Hm (point 1 0 y)) volume b t ∧
      rightOpen (fun z=>Hp z+β*(z-a)⁻¹) w b t+
        leftOpen (fun z=>Hm z+β*(z-a)⁻¹) w b t=
        (2*Real.pi:ℂ)*I*β+I*(∫y in b..t,Hp (point 1 0 y)-Hm (point 1 0 y)) := by
  have hp := analytic_right_shell Hp hw (hb.trans ht) hHp
  have hm := analytic_left_shell Hm hw (hb.trans ht) hHm
  have hP := common_principal_shells a β ha hw hb ht
  have hR := right_add hp.1 hP.1
  have hL := left_add hm.1 hP.2.1
  refine ⟨hR.1,hL.1,hp.2.1.sub hm.2.1,?_⟩
  rw [hR.2,hL.2,hp.2.2,hm.2.2,intervalIntegral.integral_sub hp.2.1 hm.2.1]
  linear_combination hP.2.2

end RWZ.SpectralAxisBlock
