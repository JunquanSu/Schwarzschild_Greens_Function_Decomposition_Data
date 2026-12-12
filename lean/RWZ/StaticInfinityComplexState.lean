import RWZ.StaticInfinityComplexAnalytic

namespace RWZ.StaticInfinityComplex
open Set Filter Complex
open scoped Topology

noncomputable def initialState (ell : ℕ) : RadialState :=
  ((staticInfinityMode .axial ell 1:ℂ),((deriv (staticInfinityMode .axial ell) (1:ℝ):ℝ):ℂ))

noncomputable def stateAt (ell : ℕ) (Z : ℂ) (t : ℝ) : RadialState :=
  propagationSeries (generator ell Z) t (initialState ell)

noncomputable def state (ell : ℕ) (Z : ℂ) : RadialState := stateAt ell Z 1
noncomputable def value (ell : ℕ) (Z : ℂ) : ℂ := (state ell Z).1
noncomputable def first (ell : ℕ) (Z : ℂ) : ℂ := (state ell Z).2

theorem stateAt_initial (ell : ℕ) (Z : ℂ) : stateAt ell Z 0=initialState ell := by
  simp [stateAt,propagation_series_initial]

theorem stateAt_hasDeriv (ell : ℕ) (hell : 2≤ell) {Z : ℂ} (hZ : Z∈domain) (t : ℝ) :
    HasDerivAt (stateAt ell Z)
      ((Z-1)*(stateAt ell Z t).2,
        (Z-1)*exteriorPotential .axial ell (point Z t)*(stateAt ell Z t).1) t := by
  have hd := propagation_action_derivative (generator_continuous ell hell hZ) (initialState ell) t
  rw [generator_apply] at hd
  exact hd

theorem state_analytic (ell : ℕ) (hell : 2≤ell) : AnalyticOnNhd ℂ (state ell) domain := by
  change AnalyticOnNhd ℂ (fun Z => propagationSeries (generator ell Z) 1 (initialState ell)) domain
  apply DifferentiableOn.analyticOnNhd _ domain_open
  exact (propagator_holomorphic ell hell 1).differentiableOn.clm_apply
    (differentiableOn_const (initialState ell))

theorem value_analytic (ell : ℕ) (hell : 2≤ell) : AnalyticOnNhd ℂ (value ell) domain :=
  ((state_analytic ell hell).differentiableOn.fst).analyticOnNhd domain_open

theorem first_analytic (ell : ℕ) (hell : 2≤ell) : AnalyticOnNhd ℂ (first ell) domain :=
  ((state_analytic ell hell).differentiableOn.snd).analyticOnNhd domain_open

theorem actual_initial_state (ell : ℕ) (hell : 2≤ell) : state ell 1=initialState ell := by
  have hd (t : ℝ) : HasDerivAt (stateAt ell 1) 0 t := by
    convert stateAt_hasDeriv ell hell (show (1:ℂ)∈domain by norm_num [domain]) t using 1
    simp
  have he := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 1 0
  rw [stateAt_initial] at he
  exact he

end RWZ.StaticInfinityComplex
