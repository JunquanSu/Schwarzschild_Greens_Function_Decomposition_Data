import RWZ.NonLatticeCutPoleChartsLeft

namespace RWZ.NonLatticeCutPole.Charts
open Set Filter Metric Complex
open NegativeRadialCharts
open scoped Topology

private theorem analytic_eq_of_left {upper : Bool} {f g : ℂ→ℂ}
    (hf : AnalyticOnNhd ℂ f (domain upper)) (hg : AnalyticOnNhd ℂ g (domain upper))
    (he : ∀r∈domain upper,r.re<0→f r=g r) : EqOn f g (domain upper) := by
  apply hf.eqOn_of_preconnected_of_eventuallyEq hg (domain_convex upper).isPreconnected (anchor_mem upper)
  have hm : anchor upper∈(domain upper)∩NegativeRadialContinuation.domain := ⟨anchor_mem upper,anchor_left upper⟩
  filter_upwards [((domain_open upper).inter NegativeRadialContinuation.domain_open).mem_nhds hm] with r hr
  exact he r hr.1 hr.2

private theorem actual_rows_eventually {L : ℝ} {β : ℝ} (hL : 0≤L) (hN : 0<β)
    {upper : Bool} {r : ℂ} (hr : r∈domain upper) (hl : r.re<0) :
    (value L β upper =ᶠ[𝓝 r] Left.value L β) ∧
    (first L β upper =ᶠ[𝓝 r] Left.first L β) := by
  have hm : r∈(domain upper)∩NegativeRadialContinuation.domain := ⟨hr,hl⟩
  constructor
  · filter_upwards [((domain_open upper).inter NegativeRadialContinuation.domain_open).mem_nhds hm] with w hw
    exact (actual_left_rows hL hN hw.1 hw.2).1
  · filter_upwards [((domain_open upper).inter NegativeRadialContinuation.domain_open).mem_nhds hm] with w hw
    exact (actual_left_rows hL hN hw.1 hw.2).2

theorem value_derivative {L : ℝ} {β : ℝ} (hL : 0≤L) (hN : 0<β) (upper : Bool) :
    EqOn (deriv (value L β upper)) (fun r : ℂ=>(r/(r-1))*first L β upper r) (domain upper) := by
  apply analytic_eq_of_left (value_analytic L β upper).deriv
    ((jacobian_analytic upper).mul (first_analytic L β upper))
  intro r hr hl
  rw [(actual_rows_eventually hL hN hr hl).1.deriv_eq,
    (Left.value_hasDeriv hL hN hl).deriv,(actual_left_rows hL hN hr hl).2]

theorem first_derivative {L : ℝ} {β : ℝ} (hL : 0≤L) (hN : 0<β) (upper : Bool) :
    EqOn (deriv (first L β upper))
      (fun r : ℂ=>(r/(r-1))*(((β:ℂ)/2)^2+complexRWPotential L r)*value L β upper r) (domain upper) := by
  apply analytic_eq_of_left (first_analytic L β upper).deriv
    (((jacobian_analytic upper).mul (analyticOnNhd_const.add (potential_analytic L upper))).mul (value_analytic L β upper))
  intro r hr hl
  rw [(actual_rows_eventually hL hN hr hl).2.deriv_eq,
    (Left.first_hasDeriv hL hN hl).deriv,(actual_left_rows hL hN hr hl).1]
  rfl

theorem value_hasDeriv {L : ℝ} {β : ℝ} (hL : 0≤L) (hN : 0<β)
    {upper : Bool} {r : ℂ} (hr : r∈domain upper) :
    HasDerivAt (value L β upper) ((r/(r-1))*first L β upper r) r :=
  ((value_analytic L β upper r hr).differentiableAt.hasDerivAt).congr_deriv (value_derivative hL hN upper hr)

theorem first_hasDeriv {L : ℝ} {β : ℝ} (hL : 0≤L) (hN : 0<β)
    {upper : Bool} {r : ℂ} (hr : r∈domain upper) :
    HasDerivAt (first L β upper)
      ((r/(r-1))*(((β:ℂ)/2)^2+complexRWPotential L r)*value L β upper r) r :=
  ((first_analytic L β upper r hr).differentiableAt.hasDerivAt).congr_deriv (first_derivative hL hN upper hr)

end RWZ.NonLatticeCutPole.Charts
