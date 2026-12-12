import RWZ.NegativeRadialContinuationReal
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex

namespace RWZ.NegativeRadialContinuation
open Set Filter Metric Complex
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

theorem far_domain_subset (L : ℝ) (N : ℕ) :
    NegativeRadialJost.domain (NegativeRadialJost.cutoff L N)⊆domain := by
  intro r hr
  have ha := NegativeRadialJost.cutoff_ge_one L N
  change r.re<0
  have : r.re< -NegativeRadialJost.cutoff L N := hr
  linarith

theorem actual_far_rows {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) :
    EqOn (value L N) (NegativeRadialJost.value L N) (NegativeRadialJost.domain (NegativeRadialJost.cutoff L N)) ∧
    EqOn (first L N) (NegativeRadialJost.first L N) (NegativeRadialJost.domain (NegativeRadialJost.cutoff L N)) := by
  constructor
  · apply analytic_eq_real_far ((value_analytic L N).mono (far_domain_subset L N))
      (NegativeRadialJost.value_analytic hL hN)
    intro x hx
    exact congrArg Prod.fst (actual_real_far_state hL hN hx)
  · apply analytic_eq_real_far ((first_analytic L N).mono (far_domain_subset L N))
      (NegativeRadialJost.first_analytic hL hN)
    intro x hx
    exact congrArg Prod.snd (actual_real_far_state hL hN hx)

theorem value_derivative {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) :
    EqOn (deriv (value L N)) (fun r : ℂ=>(r/(r-1))*first L N r) domain := by
  have hA := actual_far_rows hL hN
  have hg : AnalyticOnNhd ℂ (fun r : ℂ=>(r/(r-1))*first L N r) domain :=
    jacobian_analytic.mul (first_analytic L N)
  apply (value_analytic L N).deriv.eqOn_of_preconnected_of_eventuallyEq hg
    (convex_halfSpace_re_lt 0).isPreconnected
    (show (anchor L N:ℂ)∈domain from anchor_negative L N)
  filter_upwards [(NegativeRadialJost.domain_open (NegativeRadialJost.cutoff L N)).mem_nhds (anchor_far L N)] with r hr
  have he : value L N =ᶠ[𝓝 r] NegativeRadialJost.value L N := by
    filter_upwards [(NegativeRadialJost.domain_open (NegativeRadialJost.cutoff L N)).mem_nhds hr] with w hw
    exact hA.1 hw
  rw [he.deriv_eq,(NegativeRadialJost.value_hasDeriv hL hN hr).deriv,hA.2 hr]

theorem first_derivative {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) :
    EqOn (deriv (first L N))
      (fun r : ℂ=>(r/(r-1))*(((N:ℂ)/2)^2+complexRWPotential L r)*value L N r) domain := by
  have hA := actual_far_rows hL hN
  have hg : AnalyticOnNhd ℂ
      (fun r : ℂ=>(r/(r-1))*(((N:ℂ)/2)^2+complexRWPotential L r)*value L N r) domain :=
    (jacobian_analytic.mul (analyticOnNhd_const.add (potential_analytic L))).mul (value_analytic L N)
  apply (first_analytic L N).deriv.eqOn_of_preconnected_of_eventuallyEq hg
    (convex_halfSpace_re_lt 0).isPreconnected
    (show (anchor L N:ℂ)∈domain from anchor_negative L N)
  filter_upwards [(NegativeRadialJost.domain_open (NegativeRadialJost.cutoff L N)).mem_nhds (anchor_far L N)] with r hr
  have he : first L N =ᶠ[𝓝 r] NegativeRadialJost.first L N := by
    filter_upwards [(NegativeRadialJost.domain_open (NegativeRadialJost.cutoff L N)).mem_nhds hr] with w hw
    exact hA.2 hw
  rw [he.deriv_eq,(NegativeRadialJost.first_hasDeriv hL hN hr).deriv,hA.1 hr]

theorem value_hasDeriv {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) {r : ℂ} (hr : r∈domain) :
    HasDerivAt (value L N) ((r/(r-1))*first L N r) r :=
  ((value_analytic L N r hr).differentiableAt.hasDerivAt).congr_deriv (value_derivative hL hN hr)

theorem first_hasDeriv {L : ℝ} {N : ℕ} (hL : 0≤L) (hN : 0<N) {r : ℂ} (hr : r∈domain) :
    HasDerivAt (first L N) ((r/(r-1))*(((N:ℂ)/2)^2+complexRWPotential L r)*value L N r) r :=
  ((first_analytic L N r hr).differentiableAt.hasDerivAt).congr_deriv (first_derivative hL hN hr)

end RWZ.NegativeRadialContinuation
