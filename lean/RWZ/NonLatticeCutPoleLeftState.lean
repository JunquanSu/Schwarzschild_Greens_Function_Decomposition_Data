import RWZ.NonLatticeCutPoleLeftAnalytic
import RWZ.NegativeRadialContinuation

namespace RWZ.NonLatticeCutPole.Left
open Set Filter Complex
open NegativeRadialContinuation
open scoped Topology

noncomputable def initialState (L : ℝ) (β : ℝ) : RadialState :=
  (Far.value L β (anchor L β:ℂ),Far.first L β (anchor L β:ℂ))

noncomputable def stateAt (L : ℝ) (β : ℝ) (r : ℂ) (t : ℝ) : RadialState :=
  propagationSeries (generator L β r) t (initialState L β)

noncomputable def state (L : ℝ) (β : ℝ) (r : ℂ) : RadialState := stateAt L β r 1
noncomputable def value (L : ℝ) (β : ℝ) (r : ℂ) : ℂ := (state L β r).1
noncomputable def first (L : ℝ) (β : ℝ) (r : ℂ) : ℂ := (state L β r).2

theorem stateAt_initial (L : ℝ) (β : ℝ) (r : ℂ) : stateAt L β r 0=initialState L β := by
  simp [stateAt,propagation_series_initial]

theorem stateAt_hasDeriv (L : ℝ) (β : ℝ) {r : ℂ} (hr : r∈domain) (t : ℝ) :
    HasDerivAt (stateAt L β r) ((generator L β r t) (stateAt L β r t)) t :=
  propagation_action_derivative (generator_continuous L β hr) (initialState L β) t

theorem state_analytic (L : ℝ) (β : ℝ) : AnalyticOnNhd ℂ (state L β) domain := by
  change AnalyticOnNhd ℂ (fun r=>propagationSeries (generator L β r) 1 (initialState L β)) domain
  apply DifferentiableOn.analyticOnNhd _ domain_open
  exact (propagator_holomorphic L β 1).differentiableOn.clm_apply (differentiableOn_const _)

theorem value_analytic (L : ℝ) (β : ℝ) : AnalyticOnNhd ℂ (value L β) domain :=
  ((state_analytic L β).differentiableOn.fst).analyticOnNhd domain_open

theorem first_analytic (L : ℝ) (β : ℝ) : AnalyticOnNhd ℂ (first L β) domain :=
  ((state_analytic L β).differentiableOn.snd).analyticOnNhd domain_open

theorem actual_initial_state (L : ℝ) (β : ℝ) : state L β (anchor L β:ℂ)=initialState L β := by
  have hd (t : ℝ) : HasDerivAt (stateAt L β (anchor L β:ℂ)) 0 t := by
    convert stateAt_hasDeriv L β (show (anchor L β:ℂ)∈domain from anchor_negative L β) t using 1
    simp [generator]
  have he := is_const_of_deriv_eq_zero (fun t=>(hd t).differentiableAt) (fun t=>(hd t).deriv) 1 0
  rw [stateAt_initial] at he
  exact he

end RWZ.NonLatticeCutPole.Left
