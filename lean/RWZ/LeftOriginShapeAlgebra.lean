import RWZ.LeftOriginShapeGeometry

namespace RWZ.LeftOriginShape
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

theorem rect_leg_congr {η ε : ℝ} (hη : η=1 ∨ η= -1) (hε : 0<ε)
    {f g : ℂ→ℂ} (he : ∀z : ℂ,z≠0 → f z=g z) :
    (fun y : ℝ=>I*f (point 1 (-ε) y))=(fun y=>I*g (point 1 (-ε) y)) ∧
    (fun x : ℝ=>f (point 1 x (η*ε)))=(fun x=>g (point 1 x (η*ε))) ∧
    (fun y : ℝ=>I*f (point 1 ε y))=(fun y=>I*g (point 1 ε y)) := by
  refine ⟨?_,?_,?_⟩
  · funext y;rw [he _ (vertical_point_nonzero (neg_ne_zero.mpr hε.ne') y)]
  · funext x;exact he _ (horizontal_point_nonzero hη hε x)
  · funext y;rw [he _ (vertical_point_nonzero hε.ne' y)]

theorem rectArc_congr {η ε : ℝ} (hη : η=1 ∨ η= -1) (hε : 0<ε)
    {f g : ℂ→ℂ} (he : ∀z : ℂ,z≠0 → f z=g z) : rectArc f η ε=rectArc g η ε := by
  obtain ⟨hl,hh,hr⟩ := rect_leg_congr hη hε he
  unfold rectArc
  rw [hl,hh,hr]

theorem rect_integrable_congr {η ε : ℝ} (hη : η=1 ∨ η= -1) (hε : 0<ε)
    {f g : ℂ→ℂ} (he : ∀z : ℂ,z≠0 → f z=g z) (hg : RectIntegrable g η ε) :
    RectIntegrable f η ε := by
  obtain ⟨hl,hh,hr⟩ := rect_leg_congr hη hε he
  simpa only [RectIntegrable,hl,hh,hr] using hg

theorem rect_integrable_add {f g : ℂ→ℂ} {η ε : ℝ}
    (hf : RectIntegrable f η ε) (hg : RectIntegrable g η ε) :
    RectIntegrable (fun z=>f z+g z) η ε := by
  refine ⟨?_,hf.2.1.add hg.2.1,?_⟩
  · simpa only [mul_add] using hf.1.add hg.1
  · simpa only [mul_add] using hf.2.2.add hg.2.2

theorem rect_integrable_const_mul {f : ℂ→ℂ} {η ε : ℝ}
    (hf : RectIntegrable f η ε) (C : ℂ) : RectIntegrable (fun z=>C*f z) η ε := by
  refine ⟨?_,hf.2.1.const_mul C,?_⟩
  · simpa only [mul_left_comm I C] using hf.1.const_mul C
  · simpa only [mul_left_comm I C] using hf.2.2.const_mul C

theorem rectArc_add {f g : ℂ→ℂ} {η ε : ℝ}
    (hf : RectIntegrable f η ε) (hg : RectIntegrable g η ε) :
    rectArc (fun z=>f z+g z) η ε=rectArc f η ε+rectArc g η ε := by
  unfold rectArc
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add hf.1 hg.1,
    intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2 hg.2.2]
  ring

theorem rectArc_const_mul (f : ℂ→ℂ) (η ε : ℝ) (C : ℂ) :
    rectArc (fun z=>C*f z) η ε=C*rectArc f η ε := by
  unfold rectArc
  simp_rw [mul_left_comm I C]
  simp_rw [intervalIntegral.integral_const_mul]
  ring

end RWZ.LeftOriginShape
