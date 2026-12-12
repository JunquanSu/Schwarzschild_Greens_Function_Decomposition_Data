import RWZ.NonLatticeCutPoleChartsAnalytic

namespace RWZ.NonLatticeCutPole.Charts
open Set Filter Complex
open NegativeRadialCharts
open scoped Topology

noncomputable def initialState (L : ℝ) (β : ℝ) (upper : Bool) : RadialState :=
  (Left.value L β (anchor upper),Left.first L β (anchor upper))

noncomputable def stateAt (L : ℝ) (β : ℝ) (upper : Bool) (r : ℂ) (t : ℝ) : RadialState :=
  propagationSeries (generator L β upper r) t (initialState L β upper)

noncomputable def state (L : ℝ) (β : ℝ) (upper : Bool) (r : ℂ) : RadialState := stateAt L β upper r 1
noncomputable def value (L : ℝ) (β : ℝ) (upper : Bool) (r : ℂ) : ℂ := (state L β upper r).1
noncomputable def first (L : ℝ) (β : ℝ) (upper : Bool) (r : ℂ) : ℂ := (state L β upper r).2

theorem stateAt_initial (L : ℝ) (β : ℝ) (upper : Bool) (r : ℂ) : stateAt L β upper r 0=initialState L β upper := by
  simp [stateAt,propagation_series_initial]

theorem stateAt_hasDeriv (L : ℝ) (β : ℝ) (upper : Bool) {r : ℂ} (hr : r∈domain upper) (t : ℝ) :
    HasDerivAt (stateAt L β upper r) ((generator L β upper r t) (stateAt L β upper r t)) t :=
  propagation_action_derivative (generator_continuous L β hr) (initialState L β upper) t

theorem state_analytic (L : ℝ) (β : ℝ) (upper : Bool) : AnalyticOnNhd ℂ (state L β upper) (domain upper) := by
  change AnalyticOnNhd ℂ (fun r=>propagationSeries (generator L β upper r) 1 (initialState L β upper)) (domain upper)
  apply DifferentiableOn.analyticOnNhd _ (domain_open upper)
  exact (propagator_holomorphic L β upper 1).differentiableOn.clm_apply (differentiableOn_const _)

theorem value_analytic (L : ℝ) (β : ℝ) (upper : Bool) : AnalyticOnNhd ℂ (value L β upper) (domain upper) :=
  ((state_analytic L β upper).differentiableOn.fst).analyticOnNhd (domain_open upper)

theorem first_analytic (L : ℝ) (β : ℝ) (upper : Bool) : AnalyticOnNhd ℂ (first L β upper) (domain upper) :=
  ((state_analytic L β upper).differentiableOn.snd).analyticOnNhd (domain_open upper)

theorem actual_initial_state (L : ℝ) (β : ℝ) (upper : Bool) : state L β upper (anchor upper)=initialState L β upper := by
  have hd (t : ℝ) : HasDerivAt (stateAt L β upper (anchor upper)) 0 t := by
    convert stateAt_hasDeriv L β upper (show (anchor upper)∈domain upper from anchor_mem upper) t using 1
    simp [generator]
  have he := is_const_of_deriv_eq_zero (fun t=>(hd t).differentiableAt) (fun t=>(hd t).deriv) 1 0
  rw [stateAt_initial] at he
  exact he

end RWZ.NonLatticeCutPole.Charts
