import RWZ.NegativeRadialContinuationAnalytic

namespace RWZ.NegativeRadialContinuation
open Set Filter Complex
open scoped Topology

noncomputable def initialState (L : ℝ) (N : ℕ) : RadialState :=
  (NegativeRadialJost.value L N (anchor L N:ℂ),NegativeRadialJost.first L N (anchor L N:ℂ))

noncomputable def stateAt (L : ℝ) (N : ℕ) (r : ℂ) (t : ℝ) : RadialState :=
  propagationSeries (generator L N r) t (initialState L N)

noncomputable def state (L : ℝ) (N : ℕ) (r : ℂ) : RadialState := stateAt L N r 1
noncomputable def value (L : ℝ) (N : ℕ) (r : ℂ) : ℂ := (state L N r).1
noncomputable def first (L : ℝ) (N : ℕ) (r : ℂ) : ℂ := (state L N r).2

theorem stateAt_initial (L : ℝ) (N : ℕ) (r : ℂ) : stateAt L N r 0=initialState L N := by
  simp [stateAt,propagation_series_initial]

theorem stateAt_hasDeriv (L : ℝ) (N : ℕ) {r : ℂ} (hr : r∈domain) (t : ℝ) :
    HasDerivAt (stateAt L N r) ((generator L N r t) (stateAt L N r t)) t :=
  propagation_action_derivative (generator_continuous L N hr) (initialState L N) t

theorem state_analytic (L : ℝ) (N : ℕ) : AnalyticOnNhd ℂ (state L N) domain := by
  change AnalyticOnNhd ℂ (fun r=>propagationSeries (generator L N r) 1 (initialState L N)) domain
  apply DifferentiableOn.analyticOnNhd _ domain_open
  exact (propagator_holomorphic L N 1).differentiableOn.clm_apply (differentiableOn_const _)

theorem value_analytic (L : ℝ) (N : ℕ) : AnalyticOnNhd ℂ (value L N) domain :=
  ((state_analytic L N).differentiableOn.fst).analyticOnNhd domain_open

theorem first_analytic (L : ℝ) (N : ℕ) : AnalyticOnNhd ℂ (first L N) domain :=
  ((state_analytic L N).differentiableOn.snd).analyticOnNhd domain_open

theorem actual_initial_state (L : ℝ) (N : ℕ) : state L N (anchor L N:ℂ)=initialState L N := by
  have hd (t : ℝ) : HasDerivAt (stateAt L N (anchor L N:ℂ)) 0 t := by
    convert stateAt_hasDeriv L N (show (anchor L N:ℂ)∈domain from anchor_negative L N) t using 1
    simp [generator]
  have he := is_const_of_deriv_eq_zero (fun t=>(hd t).differentiableAt) (fun t=>(hd t).deriv) 1 0
  rw [stateAt_initial] at he
  exact he

end RWZ.NegativeRadialContinuation
