import RWZ.NegativeRadialChartsAnalytic

namespace RWZ.NegativeRadialCharts
open Set Filter Complex
open scoped Topology

noncomputable def initialState (L : ℝ) (N : ℕ) (upper : Bool) : RadialState :=
  (NegativeRadialContinuation.value L N (anchor upper),NegativeRadialContinuation.first L N (anchor upper))

noncomputable def stateAt (L : ℝ) (N : ℕ) (upper : Bool) (r : ℂ) (t : ℝ) : RadialState :=
  propagationSeries (generator L N upper r) t (initialState L N upper)

noncomputable def state (L : ℝ) (N : ℕ) (upper : Bool) (r : ℂ) : RadialState := stateAt L N upper r 1
noncomputable def value (L : ℝ) (N : ℕ) (upper : Bool) (r : ℂ) : ℂ := (state L N upper r).1
noncomputable def first (L : ℝ) (N : ℕ) (upper : Bool) (r : ℂ) : ℂ := (state L N upper r).2

theorem stateAt_initial (L : ℝ) (N : ℕ) (upper : Bool) (r : ℂ) : stateAt L N upper r 0=initialState L N upper := by
  simp [stateAt,propagation_series_initial]

theorem stateAt_hasDeriv (L : ℝ) (N : ℕ) (upper : Bool) {r : ℂ} (hr : r∈domain upper) (t : ℝ) :
    HasDerivAt (stateAt L N upper r) ((generator L N upper r t) (stateAt L N upper r t)) t :=
  propagation_action_derivative (generator_continuous L N hr) (initialState L N upper) t

theorem state_analytic (L : ℝ) (N : ℕ) (upper : Bool) : AnalyticOnNhd ℂ (state L N upper) (domain upper) := by
  change AnalyticOnNhd ℂ (fun r=>propagationSeries (generator L N upper r) 1 (initialState L N upper)) (domain upper)
  apply DifferentiableOn.analyticOnNhd _ (domain_open upper)
  exact (propagator_holomorphic L N upper 1).differentiableOn.clm_apply (differentiableOn_const _)

theorem value_analytic (L : ℝ) (N : ℕ) (upper : Bool) : AnalyticOnNhd ℂ (value L N upper) (domain upper) :=
  ((state_analytic L N upper).differentiableOn.fst).analyticOnNhd (domain_open upper)

theorem first_analytic (L : ℝ) (N : ℕ) (upper : Bool) : AnalyticOnNhd ℂ (first L N upper) (domain upper) :=
  ((state_analytic L N upper).differentiableOn.snd).analyticOnNhd (domain_open upper)

theorem actual_initial_state (L : ℝ) (N : ℕ) (upper : Bool) : state L N upper (anchor upper)=initialState L N upper := by
  have hd (t : ℝ) : HasDerivAt (stateAt L N upper (anchor upper)) 0 t := by
    convert stateAt_hasDeriv L N upper (show (anchor upper)∈domain upper from anchor_mem upper) t using 1
    simp [generator]
  have he := is_const_of_deriv_eq_zero (fun t=>(hd t).differentiableAt) (fun t=>(hd t).deriv) 1 0
  rw [stateAt_initial] at he
  exact he

end RWZ.NegativeRadialCharts
