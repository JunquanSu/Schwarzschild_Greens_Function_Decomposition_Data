import RWZ.OriginASOutgoingPullback
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.Data.Complex.FiniteDimensional

namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

def originASOutgoingDomain : Set ℂ := {0,1}ᶜ

theorem origin_as_outgoing_domain_iff (ρ : ℂ) :
    ρ∈originASOutgoingDomain ↔ ρ≠0 ∧ ρ≠1 := by
  simp [originASOutgoingDomain,not_or]

theorem origin_as_outgoing_domain_preconnected : IsPreconnected originASOutgoingDomain := by
  apply IsConnected.isPreconnected
  exact Set.Countable.isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num) (Set.to_countable {0,1})

/-- The meromorphic continuation satisfies the ORIGINAL RW equation
throughout C minus {0,1}, by analytic continuation of the actual exterior
identity. No radial ODE or connection premise is supplied. -/
theorem origin_as_outgoing_radial_equation (ell : ℕ) (hell : 2≤ell) {ρ : ℂ}
    (h0 : ρ≠0) (h1 : ρ≠1) :
    (ρ-1)/ρ*deriv (originASOutgoingXRow ell) ρ=
      ((darbouxGamma (multipoleL ell):ℂ)^2+complexRWPotential (multipoleL ell) ρ)*
        originASOutgoingRadial ell ρ := by
  let res : ℂ→ℂ := fun z => (z-1)/z*deriv (originASOutgoingXRow ell) z-
      ((darbouxGamma (multipoleL ell):ℂ)^2+complexRWPotential (multipoleL ell) z)*
        originASOutgoingRadial ell z
  have ha : AnalyticOnNhd ℂ res originASOutgoingDomain := by
    intro z hz
    rcases (origin_as_outgoing_domain_iff z).mp hz with ⟨hz0,hz1⟩
    have hV : AnalyticAt ℂ (complexRWPotential (multipoleL ell)) z :=
      ((analyticAt_id.sub analyticAt_const).mul
        ((analyticAt_const.mul analyticAt_id).sub analyticAt_const)).div
          (analyticAt_id.pow 4) (pow_ne_zero 4 hz0)
    exact (((analyticAt_id.sub analyticAt_const).div analyticAt_id hz0).mul
      (origin_as_outgoing_xrow_analytic ell hz0 hz1).deriv).sub
        ((analyticAt_const.add hV).mul (origin_as_outgoing_radial_analytic ell hz0 hz1))
  have hs : (2:ℂ)-1∈Complex.slitPlane := by norm_num [Complex.mem_slitPlane_iff]
  have hX : 0<(exteriorComplexTortoise (2:ℂ)).re := by norm_num [exteriorComplexTortoise]
  have he : res =ᶠ[𝓝 (2:ℂ)] 0 := by
    filter_upwards [origin_as_outgoing_chart_neighborhood hs hX] with z hz
    dsimp [res]
    rw [origin_as_outgoing_chart_equation ell hell hz.1 hz.2,sub_self]
  have h := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    origin_as_outgoing_domain_preconnected (by norm_num [originASOutgoingDomain] : (2:ℂ)∈originASOutgoingDomain) he
    ((origin_as_outgoing_domain_iff ρ).mpr ⟨h0,h1⟩)
  exact sub_eq_zero.mp h

/-- BOTH actual radial-state derivative rows, with the true tortoise
Jacobian rho/(rho-1), on the whole meromorphic domain. -/
theorem origin_as_outgoing_radial_state (ell : ℕ) (hell : 2≤ell) {ρ : ℂ}
    (h0 : ρ≠0) (h1 : ρ≠1) :
    HasDerivAt (originASOutgoingRadial ell) (ρ/(ρ-1)*originASOutgoingXRow ell ρ) ρ ∧
    HasDerivAt (originASOutgoingXRow ell)
      (ρ/(ρ-1)*((darbouxGamma (multipoleL ell):ℂ)^2+complexRWPotential (multipoleL ell) ρ)*
        originASOutgoingRadial ell ρ) ρ := by
  have ht := sub_ne_zero.mpr h1
  constructor
  · apply (origin_as_outgoing_radial_analytic ell h0 h1).differentiableAt.hasDerivAt.congr_deriv
    dsimp [originASOutgoingXRow]
    field_simp [h0,ht]
    ring
  · apply (origin_as_outgoing_xrow_analytic ell h0 h1).differentiableAt.hasDerivAt.congr_deriv
    have he := origin_as_outgoing_radial_equation ell hell h0 h1
    calc
      deriv (originASOutgoingXRow ell) ρ = ρ/(ρ-1)*((ρ-1)/ρ*deriv (originASOutgoingXRow ell) ρ) := by
        field_simp [h0,ht]
        ring
      _ = _ := by rw [he]; ring

end RWZ
