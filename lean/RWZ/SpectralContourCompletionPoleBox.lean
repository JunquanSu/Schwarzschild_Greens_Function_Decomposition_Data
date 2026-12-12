import RWZ.SpectralContourCompletionPoleBoxAlgebra

namespace RWZ.SpectralContourCompletion
open Set Filter Metric Complex MeasureTheory ActualFiniteSpectralContour Finset
open scoped Topology Interval BigOperators

/-- Actual finite-order physical pole rectangle. MAIN's immutable
principal-part theorem supplies every coefficient and the analytic
remainder. The rectangle period is derived with its literal CCW edges.
Only the physical bank and geometric rectangle conditions are inputs. -/
theorem actual_ordinary_pole_rectangle (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) {a : ℂ} (ha : 0<σ*a.re) :
    ∃ (m : ℕ) (R : ℝ),0<R ∧
      AnalyticAt ℂ (fun k => (k-a)^(m+1)*integrand p ell hell σ T X Y k) a ∧
      ∀ (l r b t : ℝ),l<a.re → a.re<r → b<a.im → a.im<t →
        (uIcc l r ×ℂ uIcc b t)⊆ball a R →
        (∀ z∈uIcc l r ×ℂ uIcc b t,0<σ*z.re) ∧
        RectangleIntegrable (integrand p ell hell σ T X Y) l r b t ∧
        rectangleBoundary (integrand p ell hell σ T X Y) l r b t=
          (2*Real.pi:ℂ)*I*(iteratedDeriv m
            (fun k => (k-a)^(m+1)*integrand p ell hell σ T X Y k) a/(m.factorial:ℂ)) := by
  obtain ⟨m,H,hB,hH,he⟩ := SpectralContourPole.actual_ordinary_pole_principal p ell hell hσ T X Y ha
  obtain ⟨d,hd,hHd⟩ := hH.exists_ball_analyticOnNhd
  have hopen : IsOpen {k : ℂ | 0<σ*k.re} :=
    isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)
  obtain ⟨e,he0,hebank⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds ha)
  refine ⟨m,min d e,lt_min hd he0,hB,?_⟩
  intro l r b t hl hr hb ht hrect
  have hRH : (uIcc l r ×ℂ uIcc b t)⊆ball a d := hrect.trans (ball_subset_ball (min_le_left _ _))
  have hRA : AnalyticOnNhd ℂ H (uIcc l r ×ℂ uIcc b t) := hHd.mono hRH
  have hIH := rectangle_analytic_integrable H (hl.trans hr).le (hb.trans ht).le hRA
  let c : ℕ→ℂ := fun j => iteratedDeriv j
    (fun k => (k-a)^(m+1)*integrand p ell hell σ T X Y k) a/(j.factorial:ℂ)
  have hP := rectangle_finite_laurent_sum a m c hl hr hb ht
  have hmodel := rectangle_integrable_add hP.1 hIH
  have hc := rectangle_congr_off_center a hl hr hb ht he
  refine ⟨fun z hz => hebank ((ball_subset_ball (min_le_right d e)) (hrect hz)),hc.1.mpr hmodel,?_⟩
  rw [hc.2,rectangle_boundary_add hP.1 hIH,hP.2,rectangle_boundary_analytic_zero H l r b t hRA,add_zero]

/-- A concrete automatic square can always be used as the local hole.
No unproved circle/shape homotopy is hidden in its actual evaluation. -/
theorem actual_ordinary_pole_square (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) {a : ℂ} (ha : 0<σ*a.re) :
    ∃ (m : ℕ) (R : ℝ),0<R ∧ ∀ h : ℝ,0<h → h<R →
      RectangleIntegrable (integrand p ell hell σ T X Y) (a.re-h) (a.re+h) (a.im-h) (a.im+h) ∧
      rectangleBoundary (integrand p ell hell σ T X Y) (a.re-h) (a.re+h) (a.im-h) (a.im+h)=
        (2*Real.pi:ℂ)*I*(iteratedDeriv m
          (fun k => (k-a)^(m+1)*integrand p ell hell σ T X Y k) a/(m.factorial:ℂ)) := by
  obtain ⟨m,d,hd,_,hrect⟩ := actual_ordinary_pole_rectangle p ell hell hσ T X Y ha
  refine ⟨m,d/4,by positivity,?_⟩
  intro h hh hhd
  apply (hrect (a.re-h) (a.re+h) (a.im-h) (a.im+h)
    (by linarith) (by linarith) (by linarith) (by linarith) ?_).2
  intro z hz
  change z.re∈uIcc (a.re-h) (a.re+h) ∧ z.im∈uIcc (a.im-h) (a.im+h) at hz
  rw [uIcc_of_le (by linarith : a.re-h≤a.re+h),uIcc_of_le (by linarith : a.im-h≤a.im+h)] at hz
  have hre : |(z-a).re|≤h := by
    rw [Complex.sub_re]
    exact abs_le.mpr ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩
  have him : |(z-a).im|≤h := by
    rw [Complex.sub_im]
    exact abs_le.mpr ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩
  rw [mem_ball,dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt ((add_le_add hre him).trans_lt (by linarith))

end RWZ.SpectralContourCompletion
