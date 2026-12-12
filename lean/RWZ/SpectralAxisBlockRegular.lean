import RWZ.SpectralResidueBlockEdges

namespace RWZ.SpectralAxisBlock
open Set Complex MeasureTheory ActualFiniteSpectralContour SpectralContourCompletion
open scoped Interval

/-- Actual counterclockwise three-edge right shell; its axis edge is not
integrated. This keeps a possible cut-axis pole out of every edge. -/
noncomputable def rightOpen (f : ℂ→ℂ) (w b t : ℝ) : ℂ :=
  (∫x in (0:ℝ)..w,f (point 1 x b))-(∫x in (0:ℝ)..w,f (point 1 x t))+
    I*(∫y in b..t,f (point 1 w y))

/-- Actual counterclockwise three-edge left shell. -/
noncomputable def leftOpen (f : ℂ→ℂ) (w b t : ℝ) : ℂ :=
  (∫x in -w..(0:ℝ),f (point 1 x b))-(∫x in -w..(0:ℝ),f (point 1 x t))-
    I*(∫y in b..t,f (point 1 (-w) y))

def RightIntegrable (f : ℂ→ℂ) (w b t : ℝ) : Prop :=
  IntervalIntegrable (fun x=>f (point 1 x b)) volume 0 w ∧
    IntervalIntegrable (fun x=>f (point 1 x t)) volume 0 w ∧
    IntervalIntegrable (fun y=>f (point 1 w y)) volume b t

def LeftIntegrable (f : ℂ→ℂ) (w b t : ℝ) : Prop :=
  IntervalIntegrable (fun x=>f (point 1 x b)) volume (-w) 0 ∧
    IntervalIntegrable (fun x=>f (point 1 x t)) volume (-w) 0 ∧
    IntervalIntegrable (fun y=>f (point 1 (-w) y)) volume b t

theorem analytic_right_shell (H : ℂ→ℂ) {w b t : ℝ} (hw : 0<w) (hbt : b<t)
    (hH : AnalyticOnNhd ℂ H (uIcc 0 w ×ℂ uIcc b t)) :
    RightIntegrable H w b t ∧
      IntervalIntegrable (fun y=>H (point 1 0 y)) volume b t ∧
      rightOpen H w b t=I*(∫y in b..t,H (point 1 0 y)) := by
  have hi := rectangle_analytic_integrable H hw.le hbt.le hH
  have hz := rectangle_boundary_analytic_zero H 0 w b t hH
  refine ⟨⟨hi.1,hi.2.1,hi.2.2.1⟩,hi.2.2.2,?_⟩
  unfold rectangleBoundary at hz
  unfold rightOpen
  linear_combination hz

theorem analytic_left_shell (H : ℂ→ℂ) {w b t : ℝ} (hw : 0<w) (hbt : b<t)
    (hH : AnalyticOnNhd ℂ H (uIcc (-w) 0 ×ℂ uIcc b t)) :
    LeftIntegrable H w b t ∧
      IntervalIntegrable (fun y=>H (point 1 0 y)) volume b t ∧
      leftOpen H w b t= -I*(∫y in b..t,H (point 1 0 y)) := by
  have hi := rectangle_analytic_integrable H (show -w≤0 by linarith) hbt.le hH
  have hz := rectangle_boundary_analytic_zero H (-w) 0 b t hH
  refine ⟨⟨hi.1,hi.2.1,hi.2.2.2⟩,hi.2.2.1,?_⟩
  unfold rectangleBoundary at hz
  unfold leftOpen
  linear_combination hz

theorem right_add {f g : ℂ→ℂ} {w b t : ℝ}
    (hf : RightIntegrable f w b t) (hg : RightIntegrable g w b t) :
    RightIntegrable (fun z=>f z+g z) w b t ∧
      rightOpen (fun z=>f z+g z) w b t=rightOpen f w b t+rightOpen g w b t := by
  refine ⟨⟨hf.1.add hg.1,hf.2.1.add hg.2.1,hf.2.2.add hg.2.2⟩,?_⟩
  unfold rightOpen
  rw [intervalIntegral.integral_add hf.1 hg.1,intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2 hg.2.2]
  ring

theorem left_add {f g : ℂ→ℂ} {w b t : ℝ}
    (hf : LeftIntegrable f w b t) (hg : LeftIntegrable g w b t) :
    LeftIntegrable (fun z=>f z+g z) w b t ∧
      leftOpen (fun z=>f z+g z) w b t=leftOpen f w b t+leftOpen g w b t := by
  refine ⟨⟨hf.1.add hg.1,hf.2.1.add hg.2.1,hf.2.2.add hg.2.2⟩,?_⟩
  unfold leftOpen
  rw [intervalIntegral.integral_add hf.1 hg.1,intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2 hg.2.2]
  ring

end RWZ.SpectralAxisBlock
