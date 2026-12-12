import RWZ.SpectralContourCompletionPoleBoxAlgebra

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory ActualFiniteSpectralContour
open scoped Topology Interval

/-- The scalar free inverse integrand, with the actual source +1 sign. -/
noncomputable def freeTimeScalar (τ : ℝ) (k : ℂ) : ℂ :=
  Complex.exp (-I*k*(τ:ℂ))/(2*I*k)

noncomputable def freeTimeRegular (τ : ℝ) (k : ℂ) : ℂ :=
  (1/(2*I))*dslope (fun z : ℂ => Complex.exp (-I*z*(τ:ℂ))) 0 k

/-- The filled exponential divided difference is entire. The raw product
k*f(k), whose assigned value at zero is zero, is not used as a numerator. -/
theorem free_time_regular_analytic (τ : ℝ) :
    AnalyticOnNhd ℂ (freeTimeRegular τ) Set.univ := by
  let E : ℂ→ℂ := fun z => Complex.exp (-I*z*(τ:ℂ))
  have hE : Differentiable ℂ E := by dsimp [E];fun_prop
  have hd : Differentiable ℂ (dslope E 0) := by
    intro z
    by_cases hz : z=0
    · subst z
      obtain ⟨p,hp⟩ := hE.analyticAt 0
      exact (show AnalyticAt ℂ (dslope E 0) 0 from
        ⟨p.fslope,hp.has_fpower_series_dslope_fslope⟩).differentiableAt
    · exact (differentiableAt_dslope_of_ne hz).2 (hE z)
  intro z _
  exact (hd.const_mul (1/(2*I))).analyticAt z

theorem free_time_principal_dictionary (τ : ℝ) {k : ℂ} (hk : k≠0) :
    freeTimeScalar τ k=(1/(2*I))*k⁻¹+freeTimeRegular τ k := by
  have hd := sub_smul_dslope (fun z : ℂ => Complex.exp (-I*z*(τ:ℂ))) 0 k
  simp only [sub_zero,smul_eq_mul,mul_zero,zero_mul,Complex.exp_zero] at hd
  unfold freeTimeScalar freeTimeRegular
  have he : Complex.exp (-I*k*(τ:ℂ))=
      1+k*dslope (fun z : ℂ => Complex.exp (-I*z*(τ:ℂ))) 0 k := by
    linear_combination -hd
  rw [he]
  field_simp
  ring

/-- Literal CCW finite rectangle period. It is pi, so its clockwise
top-plus-outer boundary has period -pi before any limiting operation. -/
theorem free_time_rectangle_period (τ : ℝ) {l r b t : ℝ}
    (hl : l<0) (hr : 0<r) (hb : b<0) (ht : 0<t) :
    RectangleIntegrable (freeTimeScalar τ) l r b t ∧
      rectangleBoundary (freeTimeScalar τ) l r b t=(Real.pi:ℂ) := by
  have hp := rectangle_inverse (0:ℂ) hl hr hb ht
  have hreg : AnalyticOnNhd ℂ (freeTimeRegular τ) (uIcc l r ×ℂ uIcc b t) :=
    (free_time_regular_analytic τ).mono (Set.subset_univ _)
  have hi := rectangle_analytic_integrable (freeTimeRegular τ) (by linarith) (by linarith) hreg
  have hz := rectangle_boundary_analytic_zero (freeTimeRegular τ) l r b t hreg
  have hc := rectangle_congr_off_center (0:ℂ) hl hr hb ht
    (fun z hz => free_time_principal_dictionary τ hz)
  have hsum := rectangle_integrable_add (rectangle_integrable_const_mul hp.1 (1/(2*I))) hi
  refine ⟨hc.1.mpr (by simpa only [sub_zero] using hsum),?_⟩
  rw [hc.2]
  simp only [sub_zero] at hp
  rw [rectangle_boundary_add (rectangle_integrable_const_mul hp.1 (1/(2*I))) hi,
    rectangle_boundary_const_mul,hp.2,hz,add_zero]
  field_simp
  ring

end RWZ.SpectralContourCompletion
