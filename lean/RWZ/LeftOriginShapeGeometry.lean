import RWZ.LeftOriginShapeLog

namespace RWZ.LeftOriginShape
open Set Filter Complex MeasureTheory ActualFiniteSpectralContour SpectralContourCompletion
open scoped Topology Interval

noncomputable def rectArc (f : ℂ→ℂ) (η ε : ℝ) : ℂ :=
  (∫y in (0:ℝ)..η*ε,I*f (point 1 (-ε) y))+
  (∫x in -ε..ε,f (point 1 x (η*ε)))+
  (∫y in η*ε..(0:ℝ),I*f (point 1 ε y))

def RectIntegrable (f : ℂ→ℂ) (η ε : ℝ) : Prop :=
  IntervalIntegrable (fun y=>I*f (point 1 (-ε) y)) volume 0 (η*ε) ∧
  IntervalIntegrable (fun x=>f (point 1 x (η*ε))) volume (-ε) ε ∧
  IntervalIntegrable (fun y=>I*f (point 1 ε y)) volume (η*ε) 0

theorem eta_ne_zero {η : ℝ} (hη : η=1 ∨ η= -1) : η≠0 := by
  rcases hη with rfl|rfl <;> norm_num

theorem height_bounds {η ε y : ℝ} (hη : η=1 ∨ η= -1) (hε : 0<ε)
    (hy : y∈uIcc 0 (η*ε)) : |y|≤ε ∧ 0≤η*y := by
  rcases hη with rfl|rfl
  · simp only [one_mul,uIcc_of_le hε.le] at hy ⊢
    exact ⟨by rw [abs_of_nonneg hy.1];exact hy.2,hy.1⟩
  · simp only [neg_one_mul,uIcc_of_ge (neg_nonpos.mpr hε.le)] at hy ⊢
    exact ⟨by rw [abs_of_nonpos hy.2];linarith [hy.1],neg_nonneg.mpr hy.2⟩

theorem vertical_point_nonzero {x : ℝ} (hx : x≠0) (y : ℝ) : point 1 x y≠0 := by
  intro h
  have hr := congrArg Complex.re h
  simp only [(point_components 1 x y).1,one_mul,Complex.zero_re] at hr
  exact hx hr

theorem horizontal_point_nonzero {η ε : ℝ} (hη : η=1 ∨ η= -1) (hε : 0<ε)
    (x : ℝ) : point 1 x (η*ε)≠0 := by
  intro h
  have hi := congrArg Complex.im h
  simp only [(point_components 1 x (η*ε)).2,Complex.zero_im] at hi
  exact (mul_ne_zero (eta_ne_zero hη) hε.ne') hi

theorem point_norm_le {x y ε : ℝ} (hx : |x|≤ε) (hy : |y|≤ε) :
    ‖point 1 x y‖≤2*ε := by
  have h := Complex.norm_le_abs_re_add_abs_im (point 1 x y)
  rw [(point_components 1 x y).1,(point_components 1 x y).2,one_mul] at h
  linarith

theorem vertical_half_domain {η ε x y : ℝ} (hη : η=1 ∨ η= -1) (hε : 0<ε)
    (hx : x≠0) (hy : y∈uIcc 0 (η*ε)) :
    point 1 x y≠0 ∧ 0≤η*(point 1 x y).im :=
  ⟨vertical_point_nonzero hx y,by simpa only [(point_components 1 x y).2] using (height_bounds hη hε hy).2⟩

theorem horizontal_half_domain {η ε x : ℝ} (hη : η=1 ∨ η= -1) (hε : 0<ε) :
    point 1 x (η*ε)≠0 ∧ 0≤η*(point 1 x (η*ε)).im := by
  refine ⟨horizontal_point_nonzero hη hε x,?_⟩
  rw [(point_components 1 x (η*ε)).2]
  rcases hη with rfl|rfl <;> simp <;> exact hε.le

end RWZ.LeftOriginShape
