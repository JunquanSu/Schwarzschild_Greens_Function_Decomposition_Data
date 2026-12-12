import RWZ.StaticInfinityComplexReal
import RWZ.StaticHorizonComplexReal
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex

namespace RWZ.StaticInfinityComplex
open Set Filter Metric Complex
open scoped Topology

private theorem analytic_eq_of_real {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f domain) (hg : AnalyticOnNhd ℂ g domain)
    (he : ∀ x : ℝ,0<x → f (x:ℂ)=g (x:ℂ)) : EqOn f g domain := by
  apply hf.eqOn_of_preconnected_of_mem_closure hg (convex_halfSpace_re_gt 0).isPreconnected
    (show (1:ℂ)∈domain by norm_num [domain])
  rw [Metric.mem_closure_iff]
  intro ε hε
  let x : ℝ := 1+ε/2
  have hx : 0<x := by dsimp [x];linarith
  refine ⟨(x:ℂ),⟨he x hx,?_⟩,?_⟩
  · simp only [mem_singleton_iff]
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.ofReal_re,Complex.one_re] at hr
    dsimp [x] at hr
    linarith
  · have h : (1:ℂ)-(x:ℂ)=((-ε/2:ℝ):ℂ) := by dsimp [x];push_cast;ring
    rw [dist_eq_norm,h,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith : -ε/2<0)]
    linarith

private theorem real_value_derivative (ell : ℕ) (hell : 2≤ell) {x : ℝ} (hx : 0<x) :
    deriv (value ell) (x:ℂ)=first ell (x:ℂ) := by
  have hd := ((value_analytic ell hell (x:ℂ) hx).differentiableAt.hasDerivAt).comp_ofReal
  have he : (fun y : ℝ => (staticInfinityMode .axial ell y:ℂ)) =ᶠ[𝓝 x]
      (fun y : ℝ => value ell (y:ℂ)) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact (actual_real_rows ell hell hy).1.symm
  have hk := ((static_infinity_actual_mode_derivative .axial ell hell x).differentiableAt.hasDerivAt).ofReal_comp
  exact ((hd.congr_of_eventuallyEq he).unique hk).trans (actual_real_rows ell hell hx).2.symm

private theorem real_first_derivative (ell : ℕ) (hell : 2≤ell) {x : ℝ} (hx : 0<x) :
    deriv (first ell) (x:ℂ)=exteriorPotential .axial ell (x:ℂ)*value ell (x:ℂ) := by
  have hd := ((first_analytic ell hell (x:ℂ) hx).differentiableAt.hasDerivAt).comp_ofReal
  have he : (fun y : ℝ => ((deriv (staticInfinityMode .axial ell) y:ℝ):ℂ)) =ᶠ[𝓝 x]
      (fun y : ℝ => first ell (y:ℂ)) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact (actual_real_rows ell hell hy).2.symm
  have hk := (static_infinity_actual_mode_ode .axial ell hell x).ofReal_comp
  have h := (hd.congr_of_eventuallyEq he).unique hk
  rw [exterior_potential_real .axial ell hell x hx,(actual_real_rows ell hell hx).1]
  simpa only [Complex.ofReal_mul] using h

theorem value_derivative (ell : ℕ) (hell : 2≤ell) : EqOn (deriv (value ell)) (first ell) domain :=
  analytic_eq_of_real (value_analytic ell hell).deriv (first_analytic ell hell)
    (fun _ hx => real_value_derivative ell hell hx)

theorem first_derivative (ell : ℕ) (hell : 2≤ell) :
    EqOn (deriv (first ell)) (fun Z => exteriorPotential .axial ell Z*value ell Z) domain := by
  have hq : AnalyticOnNhd ℂ (exteriorPotential .axial ell) domain :=
    fun Z hZ => exterior_potential_analytic .axial ell hell Z (Or.inl hZ)
  exact analytic_eq_of_real (first_analytic ell hell).deriv (hq.mul (value_analytic ell hell))
    (fun _ hx => real_first_derivative ell hell hx)

/-- Actual complex spatial value and first derivative of the SAME staticUP. -/
theorem value_hasDeriv (ell : ℕ) (hell : 2≤ell) {Z : ℂ} (hZ : Z∈domain) :
    HasDerivAt (value ell) (first ell Z) Z := by
  have hd := (value_analytic ell hell Z hZ).differentiableAt.hasDerivAt
  rw [value_derivative ell hell hZ] at hd
  exact hd

theorem first_hasDeriv (ell : ℕ) (hell : 2≤ell) {Z : ℂ} (hZ : Z∈domain) :
    HasDerivAt (first ell) (exteriorPotential .axial ell Z*value ell Z) Z := by
  have hd := (first_analytic ell hell Z hZ).differentiableAt.hasDerivAt
  rw [first_derivative ell hell hZ] at hd
  exact hd

theorem ordinary_rows (ell : ℕ) (hell : 2≤ell) {Z : ℂ} (hZ : Z∈domain) :
    HasDerivAt (value ell) (first ell Z) Z ∧
      HasDerivAt (deriv (value ell)) (exteriorPotential .axial ell Z*value ell Z) Z := by
  refine ⟨value_hasDeriv ell hell hZ,?_⟩
  apply (first_hasDeriv ell hell hZ).congr_of_eventuallyEq
  filter_upwards [domain_open.mem_nhds hZ] with W hW
  exact (value_hasDeriv ell hell hW).deriv

/-- Actual horizon/static-UP Wronskian, with the physical source convention. -/
theorem actual_wronskian (ell : ℕ) (hell : 2≤ell) {Z : ℂ} (hZ : Z∈domain) :
    StaticHorizonComplex.value ell Z*first ell Z-
      value ell Z*StaticHorizonComplex.first ell Z=-(staticInfinityNormalization ell:ℂ) := by
  have hH : AnalyticOnNhd ℂ (StaticHorizonComplex.value ell) domain := by
    apply DifferentiableOn.analyticOnNhd _ domain_open
    intro W hW
    exact (StaticHorizonComplex.value_hasDeriv ell (Or.inl hW)).differentiableAt.differentiableWithinAt
  have hHp : AnalyticOnNhd ℂ (StaticHorizonComplex.first ell) domain := by
    apply DifferentiableOn.analyticOnNhd _ domain_open
    intro W hW
    exact (StaticHorizonComplex.first_hasDeriv ell hell (Or.inl hW)).differentiableAt.differentiableWithinAt
  have he := analytic_eq_of_real
    ((hH.mul (first_analytic ell hell)).sub ((value_analytic ell hell).mul hHp))
    (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : ℂ => -(staticInfinityNormalization ell:ℂ)) domain)
    (fun x hx => by
      change StaticHorizonComplex.value ell (x:ℂ)*first ell (x:ℂ)-
        value ell (x:ℂ)*StaticHorizonComplex.first ell (x:ℂ)=-(staticInfinityNormalization ell:ℂ)
      rw [StaticHorizonComplex.real_value ell hx,StaticHorizonComplex.real_first ell hx,
        (actual_real_rows ell hell hx).1,(actual_real_rows ell hell hx).2]
      exact_mod_cast static_infinity_actual_wronskian .axial ell hell x)
  exact he hZ

theorem actual_wronskian_nonzero (ell : ℕ) (hell : 2≤ell) {Z : ℂ} (hZ : Z∈domain) :
    StaticHorizonComplex.value ell Z*first ell Z-
      value ell Z*StaticHorizonComplex.first ell Z≠0 := by
  rw [actual_wronskian ell hell hZ]
  exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (static_infinity_normalization_positive ell).ne')

/-- The selected actual static field is not the zero function. -/
theorem actual_value_nontrivial (ell : ℕ) (hell : 2≤ell) :
    ∃ Z∈domain,value ell Z≠0 := by
  have he := (static_infinity_actual_mode_normalized .axial ell hell).eventually_ne
    (by norm_num : (1:ℝ)≠0)
  obtain ⟨x,hx,hn⟩ := ((eventually_gt_atTop (0:ℝ)).and he).exists
  have hm : staticInfinityMode .axial ell x≠0 := by intro h;simp [h] at hn
  refine ⟨(x:ℂ),hx,?_⟩
  rw [(actual_real_rows ell hell hx).1]
  exact Complex.ofReal_ne_zero.mpr hm

end RWZ.StaticInfinityComplex
