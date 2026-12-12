import RWZ.SpectralContourCompletionASGerm
import RWZ.SpectralContourCompletionArc

namespace RWZ.SpectralContourCompletion
open Set Filter Metric Complex MeasureTheory
open scoped Topology Interval

noncomputable def angleStart (σ : ℝ) : ℝ := -σ*Real.pi/2
noncomputable def angleEnd (σ : ℝ) : ℝ := angleStart σ+Real.pi

theorem angle_width (σ : ℝ) : angleEnd σ-angleStart σ=Real.pi := by
  unfold angleEnd
  ring

theorem angle_order (σ : ℝ) : angleStart σ<angleEnd σ := by
  have := Real.pi_pos
  unfold angleEnd
  linarith

theorem as_circle_real (ell : ℕ) (r θ : ℝ) :
    (circleMap (kStar ell) r θ).re=r*Real.cos θ := by
  simp [circleMap,Complex.add_re,k_star_real,Complex.mul_re,Complex.exp_re,Complex.mul_im]

/-- Each OPEN semicircle is on the genuinely corresponding physical
bank. Endpoints are handled as measure-zero endpoints, not mislabelled. -/
theorem as_circle_side (ell : ℕ) {σ r θ : ℝ} (hσ : σ=1 ∨ σ= -1) (hr : 0<r)
    (hθ : θ∈Ioo (angleStart σ) (angleEnd σ)) :
    circleMap (kStar ell) r θ∈kSide σ := by
  change 0<σ*(circleMap (kStar ell) r θ).re
  rw [as_circle_real]
  rcases hσ with rfl|rfl
  · simp only [one_mul]
    apply mul_pos hr (Real.cos_pos_of_mem_Ioo ?_)
    dsimp [angleStart,angleEnd] at hθ
    exact ⟨by linarith [hθ.1],by linarith [hθ.2]⟩
  · simp only [neg_one_mul]
    have hc : Real.cos θ<0 := by
      apply Real.cos_neg_of_pi_div_two_lt_of_lt
      · dsimp [angleStart] at hθ
        linarith [hθ.1]
      · dsimp [angleStart,angleEnd] at hθ
        linarith [hθ.2]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hr hc)

noncomputable def asArcDensity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ T X Y r θ : ℝ) : ℂ :=
  deriv (circleMap (kStar ell) r) θ •
    ActualFiniteSpectralContour.integrand p ell hell σ T X Y (circleMap (kStar ell) r θ)

noncomputable def asBankArc (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ T X Y r : ℝ) : ℂ :=
  ∫ θ in (angleStart σ)..(angleEnd σ),asArcDensity p ell hell σ T X Y r θ

/-- Actual physical tangent density agrees, almost everywhere on the
whole finite angle interval, with the derived analytic numerator. This
does not integrate through a frequency pole: every radius is positive. -/
theorem actual_as_arc_density_ae (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) :
    ∃ δ : ℝ,0<δ ∧ ∀ r : ℝ,0<r → r<δ →
      (fun θ => asArcDensity p ell hell σ T X Y r θ)=ᵐ[
        volume.restrict (Ι (angleStart σ) (angleEnd σ))]
        (fun θ => I*asNumerator p ell σ T X Y (circleMap (kStar ell) r θ)) := by
  obtain ⟨δ,hδ,he⟩ := Metric.mem_nhdsWithin_iff.mp (actual_as_numerator_overlap p ell hell hσ T X Y)
  refine ⟨δ,hδ,fun r hr hrr => ?_⟩
  apply (ae_restrict_iff' measurableSet_uIoc).mpr
  filter_upwards [Ioo_ae_eq_Ioc (μ:=volume) (a:=angleStart σ) (b:=angleEnd σ)] with θ hθeq hθ
  rw [uIoc_of_le (angle_order σ).le] at hθ
  have hθo : θ∈Ioo (angleStart σ) (angleEnd σ) := by
    exact Eq.mpr hθeq hθ
  have hb : circleMap (kStar ell) r θ∈ball (kStar ell) δ := by
    rw [mem_ball,dist_eq_norm,circleMap_sub_center,norm_circleMap_zero,abs_of_pos hr]
    exact hrr
  have hh := he ⟨hb,as_circle_side ell hσ hr hθo⟩
  change ActualFiniteSpectralContour.integrand p ell hell σ T X Y (circleMap (kStar ell) r θ)=
    asNumerator p ell σ T X Y (circleMap (kStar ell) r θ)/(circleMap (kStar ell) r θ-kStar ell) at hh
  unfold asArcDensity
  rw [hh]
  exact circle_pole_density _ _ hr.ne' θ

end RWZ.SpectralContourCompletion
