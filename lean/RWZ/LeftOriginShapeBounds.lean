import RWZ.LeftOriginShapeAlgebra

namespace RWZ.LeftOriginShape
open Set Filter Complex MeasureTheory Metric ActualFiniteSpectralContour
open scoped Topology Interval

theorem rect_height_abs {η ε : ℝ} (hη : η=1 ∨ η= -1) (hε : 0<ε) : |η*ε|=ε := by
  rcases hη with rfl|rfl <;> simp [abs_of_pos hε]

theorem horizontal_mem_closedBall {η ε ρ x : ℝ} (hη : η=1 ∨ η= -1)
    (hε : 0<ε) (hρ : 2*ε≤ρ) (hx : x∈uIcc (-ε) ε) :
    point 1 x (η*ε)∈closedBall 0 ρ := by
  rw [uIcc_of_le (by linarith : -ε≤ε)] at hx
  have hxn : |x|≤ε := abs_le.mpr hx
  have hyn : |η*ε|≤ε := (rect_height_abs hη hε).le
  change dist (point 1 x (η*ε)) 0≤ρ
  rw [dist_eq_norm,sub_zero]
  exact (point_norm_le hxn hyn).trans hρ

theorem vertical_mem_closedBall {η ε ρ x y : ℝ} (hη : η=1 ∨ η= -1)
    (hε : 0<ε) (hρ : 2*ε≤ρ) (hx : |x|≤ε) (hy : y∈uIcc 0 (η*ε)) :
    point 1 x y∈closedBall 0 ρ := by
  change dist (point 1 x y) 0≤ρ
  rw [dist_eq_norm,sub_zero]
  exact (point_norm_le hx (height_bounds hη hε hy).1).trans hρ

theorem continuous_rect_integrable {η ε ρ : ℝ} (hη : η=1 ∨ η= -1)
    (hε : 0<ε) (hρ : 2*ε≤ρ) {f : ℂ→ℂ} (hc : ContinuousOn f (closedBall 0 ρ)) :
    RectIntegrable f η ε := by
  have hl : ContinuousOn (fun y : ℝ=>f (point 1 (-ε) y)) (uIcc 0 (η*ε)) :=
    hc.comp (by unfold point;fun_prop) (fun y hy=>vertical_mem_closedBall hη hε hρ
      (show |-ε|≤ε by simp [abs_of_pos hε]) hy)
  have hh : ContinuousOn (fun x : ℝ=>f (point 1 x (η*ε))) (uIcc (-ε) ε) :=
    hc.comp (by unfold point;fun_prop) (fun x hx=>horizontal_mem_closedBall hη hε hρ hx)
  have hr : ContinuousOn (fun y : ℝ=>f (point 1 ε y)) (uIcc (η*ε) 0) :=
    hc.comp (by unfold point;fun_prop) (fun y hy=>vertical_mem_closedBall hη hε hρ
      (show |ε|≤ε by simp [abs_of_pos hε]) (by rwa [uIcc_comm] at hy))
  exact ⟨(continuousOn_const.mul hl).intervalIntegrable,hh.intervalIntegrable,
    (continuousOn_const.mul hr).intervalIntegrable⟩

/-- Continuity at every nonzero compatible point suffices. The origin
itself is never evaluated on these three closed edges. -/
theorem halfplane_continuous_rect_integrable {η ε : ℝ} (hη : η=1 ∨ η= -1)
    (hε : 0<ε) {f : ℂ→ℂ}
    (hc : ∀z : ℂ,z≠0 → 0≤η*z.im → ContinuousAt f z) :
    RectIntegrable f η ε := by
  have hl : ContinuousOn (fun y : ℝ=>f (point 1 (-ε) y)) (uIcc 0 (η*ε)) := by
    intro y hy
    have hd := vertical_half_domain hη hε (neg_ne_zero.mpr hε.ne') hy
    exact ((hc _ hd.1 hd.2).comp (f:=fun y : ℝ=>point 1 (-ε) y)
      (by unfold point;fun_prop)).continuousWithinAt
  have hh : ContinuousOn (fun x : ℝ=>f (point 1 x (η*ε))) (uIcc (-ε) ε) := by
    intro x hx
    have hd := horizontal_half_domain (x:=x) hη hε
    exact ((hc _ hd.1 hd.2).comp (f:=fun x : ℝ=>point 1 x (η*ε))
      (by unfold point;fun_prop)).continuousWithinAt
  have hr : ContinuousOn (fun y : ℝ=>f (point 1 ε y)) (uIcc (η*ε) 0) := by
    intro y hy
    have hd := vertical_half_domain hη hε hε.ne' (by rwa [uIcc_comm] at hy)
    exact ((hc _ hd.1 hd.2).comp (f:=fun y : ℝ=>point 1 ε y)
      (by unfold point;fun_prop)).continuousWithinAt
  exact ⟨(continuousOn_const.mul hl).intervalIntegrable,hh.intervalIntegrable,
    (continuousOn_const.mul hr).intervalIntegrable⟩

/-- Total path length is4epsilon. Physical consumers supply genuine
integrability separately from this elementary norm estimate. -/
theorem rectArc_norm_le {η ε ρ K : ℝ} (hη : η=1 ∨ η= -1)
    (hε : 0<ε) (hρ : 2*ε≤ρ) {f : ℂ→ℂ}
    (hb : ∀z∈closedBall (0:ℂ) ρ,z≠0 → ‖f z‖≤K) :
    ‖rectArc f η ε‖≤4*K*ε := by
  have hl : ‖∫y in (0:ℝ)..η*ε,I*f (point 1 (-ε) y)‖≤K*ε := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=0) (b:=η*ε) (f:=fun y=>I*f (point 1 (-ε) y)) (C:=K) (by
        intro y hy
        rw [norm_mul,norm_I,one_mul]
        exact hb _ (vertical_mem_closedBall hη hε hρ
          (by simp [abs_of_pos hε]) (uIoc_subset_uIcc hy))
          (vertical_point_nonzero (neg_ne_zero.mpr hε.ne') y))
    simpa only [sub_zero,rect_height_abs hη hε] using h
  have hh : ‖∫x in -ε..ε,f (point 1 x (η*ε))‖≤K*(2*ε) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:= -ε) (b:=ε) (f:=fun x=>f (point 1 x (η*ε))) (C:=K) (by
        intro x hx
        exact hb _ (horizontal_mem_closedBall hη hε hρ (uIoc_subset_uIcc hx))
          (horizontal_point_nonzero hη hε x))
    have he : |ε- -ε|=2*ε := by rw [abs_of_nonneg (by linarith : 0≤ε- -ε)];ring
    simpa only [he] using h
  have hr : ‖∫y in η*ε..(0:ℝ),I*f (point 1 ε y)‖≤K*ε := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=η*ε) (b:=0) (f:=fun y=>I*f (point 1 ε y)) (C:=K) (by
        intro y hy
        rw [norm_mul,norm_I,one_mul]
        exact hb _ (vertical_mem_closedBall hη hε hρ
          (by simp [abs_of_pos hε]) (by simpa only [uIcc_comm] using (uIoc_subset_uIcc hy)))
          (vertical_point_nonzero hε.ne' y))
    simpa only [zero_sub,abs_neg,rect_height_abs hη hε] using h
  unfold rectArc
  calc
    _≤_ := (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _≤K*ε+K*(2*ε)+K*ε := add_le_add (add_le_add hl hh) hr
    _=_ := by ring

end RWZ.LeftOriginShape
