import RWZ.NegativeRadialChartsLeft

namespace RWZ.NegativeRadialCharts
open Set Filter Metric Complex
open scoped Topology

private theorem analytic_eq_of_left {upper : Bool} {f g : ℂ→ℂ}
    (hf : AnalyticOnNhd ℂ f (domain upper)) (hg : AnalyticOnNhd ℂ g (domain upper))
    (he : ∀r∈domain upper,r.re<0→f r=g r) : EqOn f g (domain upper) := by
  apply hf.eqOn_of_preconnected_of_eventuallyEq hg (domain_convex upper).isPreconnected (anchor_mem upper)
  have hm : anchor upper∈(domain upper)∩NegativeRadialContinuation.domain := ⟨anchor_mem upper,anchor_left upper⟩
  filter_upwards [((domain_open upper).inter NegativeRadialContinuation.domain_open).mem_nhds hm] with r hr
  exact he r hr.1 hr.2

theorem jacobian_analytic (upper : Bool) :
    AnalyticOnNhd ℂ (fun r : ℂ=>r/(r-1)) (domain upper) :=
  fun _ hr=>analyticAt_id.div (analyticAt_id.sub analyticAt_const) (shifted_nonzero hr)

private theorem actual_rows_eventually {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N)
    {upper : Bool} {r : ℂ} (hr : r∈domain upper) (hl : r.re<0) :
    (value L N upper =ᶠ[𝓝 r] NegativeRadialContinuation.value L N) ∧
    (first L N upper =ᶠ[𝓝 r] NegativeRadialContinuation.first L N) := by
  have hm : r∈(domain upper)∩NegativeRadialContinuation.domain := ⟨hr,hl⟩
  constructor
  · filter_upwards [((domain_open upper).inter NegativeRadialContinuation.domain_open).mem_nhds hm] with w hw
    exact (actual_left_rows hL hN hw.1 hw.2).1
  · filter_upwards [((domain_open upper).inter NegativeRadialContinuation.domain_open).mem_nhds hm] with w hw
    exact (actual_left_rows hL hN hw.1 hw.2).2

theorem value_derivative {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) (upper : Bool) :
    EqOn (deriv (value L N upper)) (fun r : ℂ=>(r/(r-1))*first L N upper r) (domain upper) := by
  apply analytic_eq_of_left (value_analytic L N upper).deriv
    ((jacobian_analytic upper).mul (first_analytic L N upper))
  intro r hr hl
  rw [(actual_rows_eventually hL hN hr hl).1.deriv_eq,
    (NegativeRadialContinuation.value_hasDeriv hL hN hl).deriv,(actual_left_rows hL hN hr hl).2]

theorem first_derivative {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) (upper : Bool) :
    EqOn (deriv (first L N upper))
      (fun r : ℂ=>(r/(r-1))*(((N:ℂ)/2)^2+complexRWPotential L r)*value L N upper r) (domain upper) := by
  apply analytic_eq_of_left (first_analytic L N upper).deriv
    (((jacobian_analytic upper).mul (analyticOnNhd_const.add (potential_analytic L upper))).mul (value_analytic L N upper))
  intro r hr hl
  rw [(actual_rows_eventually hL hN hr hl).2.deriv_eq,
    (NegativeRadialContinuation.first_hasDeriv hL hN hl).deriv,(actual_left_rows hL hN hr hl).1]
  rfl

theorem value_hasDeriv {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N)
    {upper : Bool} {r : ℂ} (hr : r∈domain upper) :
    HasDerivAt (value L N upper) ((r/(r-1))*first L N upper r) r :=
  ((value_analytic L N upper r hr).differentiableAt.hasDerivAt).congr_deriv (value_derivative hL hN upper hr)

theorem first_hasDeriv {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N)
    {upper : Bool} {r : ℂ} (hr : r∈domain upper) :
    HasDerivAt (first L N upper)
      ((r/(r-1))*(((N:ℂ)/2)^2+complexRWPotential L r)*value L N upper r) r :=
  ((first_analytic L N upper r hr).differentiableAt.hasDerivAt).congr_deriv (first_derivative hL hN upper hr)

end RWZ.NegativeRadialCharts
