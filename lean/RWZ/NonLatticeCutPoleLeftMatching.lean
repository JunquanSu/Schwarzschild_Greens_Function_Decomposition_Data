import RWZ.NonLatticeCutPoleLeftReal
import RWZ.NegativeRadialContinuation

namespace RWZ.NonLatticeCutPole.Left
open Set Filter Metric Complex
open NegativeRadialContinuation
open scoped Topology

private theorem analytic_eq_real_far {A : ℝ} {f g : ℂ→ℂ}
    (hf : AnalyticOnNhd ℂ f (NegativeRadialJost.domain A))
    (hg : AnalyticOnNhd ℂ g (NegativeRadialJost.domain A))
    (he : ∀x : ℝ,x< -A→f (x:ℂ)=g (x:ℂ)) : EqOn f g (NegativeRadialJost.domain A) := by
  apply hf.eqOn_of_preconnected_of_mem_closure hg (convex_halfSpace_re_lt (-A)).isPreconnected
    (show ((-A-1:ℝ):ℂ)∈NegativeRadialJost.domain A by change -A-1< -A;linarith)
  rw [Metric.mem_closure_iff]
  intro ε hε
  let x : ℝ := -A-1-ε/2
  have hx : x< -A := by dsimp [x];linarith
  refine ⟨(x:ℂ),⟨he x hx,?_⟩,?_⟩
  · simp only [mem_singleton_iff]
    intro hh
    have h := congrArg Complex.re hh
    simp only [Complex.ofReal_re] at h
    dsimp [x] at h
    linarith
  · have hh : (x:ℂ)-((-A-1:ℝ):ℂ)=((-ε/2:ℝ):ℂ) := by
      dsimp [x]
      push_cast
      ring
    rw [dist_eq_norm,norm_sub_rev,hh,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith : -ε/2<0)]
    linarith

theorem far_domain_subset (L : ℝ) (β : ℝ) :
    NegativeRadialJost.domain (Far.cutoff L β)⊆domain := by
  intro r hr
  have ha := Far.cutoff_ge_one L β
  change r.re<0
  have : r.re< -Far.cutoff L β := hr
  linarith

theorem actual_far_rows {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β) :
    EqOn (value L β) (Far.value L β) (NegativeRadialJost.domain (Far.cutoff L β)) ∧
    EqOn (first L β) (Far.first L β) (NegativeRadialJost.domain (Far.cutoff L β)) := by
  constructor
  · apply analytic_eq_real_far ((value_analytic L β).mono (far_domain_subset L β))
      (Far.value_analytic hL hβ)
    intro x hx
    exact congrArg Prod.fst (actual_real_far_state hL hβ hx)
  · apply analytic_eq_real_far ((first_analytic L β).mono (far_domain_subset L β))
      (Far.first_analytic hL hβ)
    intro x hx
    exact congrArg Prod.snd (actual_real_far_state hL hβ hx)

theorem value_derivative {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β) :
    EqOn (deriv (value L β)) (fun r : ℂ=>(r/(r-1))*first L β r) domain := by
  have hA := actual_far_rows hL hβ
  have hg : AnalyticOnNhd ℂ (fun r : ℂ=>(r/(r-1))*first L β r) domain :=
    jacobian_analytic.mul (first_analytic L β)
  apply (value_analytic L β).deriv.eqOn_of_preconnected_of_eventuallyEq hg
    (convex_halfSpace_re_lt 0).isPreconnected
    (show (anchor L β:ℂ)∈domain from anchor_negative L β)
  filter_upwards [(NegativeRadialJost.domain_open (Far.cutoff L β)).mem_nhds (anchor_far L β)] with r hr
  have he : value L β =ᶠ[𝓝 r] Far.value L β := by
    filter_upwards [(NegativeRadialJost.domain_open (Far.cutoff L β)).mem_nhds hr] with w hw
    exact hA.1 hw
  rw [he.deriv_eq,(Far.value_hasDeriv hL hβ hr).deriv,hA.2 hr]

theorem first_derivative {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β) :
    EqOn (deriv (first L β))
      (fun r : ℂ=>(r/(r-1))*(((β:ℂ)/2)^2+complexRWPotential L r)*value L β r) domain := by
  have hA := actual_far_rows hL hβ
  have hg : AnalyticOnNhd ℂ
      (fun r : ℂ=>(r/(r-1))*(((β:ℂ)/2)^2+complexRWPotential L r)*value L β r) domain :=
    (jacobian_analytic.mul (analyticOnNhd_const.add (potential_analytic L))).mul (value_analytic L β)
  apply (first_analytic L β).deriv.eqOn_of_preconnected_of_eventuallyEq hg
    (convex_halfSpace_re_lt 0).isPreconnected
    (show (anchor L β:ℂ)∈domain from anchor_negative L β)
  filter_upwards [(NegativeRadialJost.domain_open (Far.cutoff L β)).mem_nhds (anchor_far L β)] with r hr
  have he : first L β =ᶠ[𝓝 r] Far.first L β := by
    filter_upwards [(NegativeRadialJost.domain_open (Far.cutoff L β)).mem_nhds hr] with w hw
    exact hA.2 hw
  rw [he.deriv_eq,(Far.first_hasDeriv hL hβ hr).deriv,hA.1 hr]

theorem value_hasDeriv {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β) {r : ℂ} (hr : r∈domain) :
    HasDerivAt (value L β) ((r/(r-1))*first L β r) r :=
  ((value_analytic L β r hr).differentiableAt.hasDerivAt).congr_deriv (value_derivative hL hβ hr)

theorem first_hasDeriv {L : ℝ} {β : ℝ} (hL : 0≤L) (hβ : 0<β) {r : ℂ} (hr : r∈domain) :
    HasDerivAt (first L β) ((r/(r-1))*(((β:ℂ)/2)^2+complexRWPotential L r)*value L β r) r :=
  ((first_analytic L β r hr).differentiableAt.hasDerivAt).congr_deriv (first_derivative hL hβ hr)

end RWZ.NonLatticeCutPole.Left
