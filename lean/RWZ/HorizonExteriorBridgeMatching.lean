import RWZ.HorizonExteriorBridgeIdentity

/-! Both actual state families are restrictions of the constructed global
strip state. Desired matching identities are conclusions, never premises. -/
namespace RWZ
open Real Complex Set Filter Metric ExteriorJost
open scoped Topology
set_option maxHeartbeats 1000000

theorem horizon_exterior_bridge_matches_left (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (s : ℂ) (hs : HorizonNonresonant s) {X : ℂ} (hX : X∈horizonExteriorBridgeLeftDomain) :
    horizonExteriorBridgeState p ell hell s X=
      (horizonExteriorStateLeftH p ell hell s X,horizonExteriorStateLeftFirst p ell hell s X) := by
  let L : ℂ → RadialState := fun Y =>
    (horizonExteriorStateLeftH p ell hell s Y,horizonExteriorStateLeftFirst p ell hell s Y)
  have hL : AnalyticOnNhd ℂ L horizonExteriorBridgeLeftDomain := by
    apply DifferentiableOn.analyticOnNhd _ horizon_exterior_bridge_left_domain_open
    intro Y hY
    have hd := horizon_exterior_state_left_system p ell hell s hs hY.2
    exact (hd.1.prodMk hd.2).differentiableAt.differentiableWithinAt
  have hh := horizon_exterior_bridge_real_identity
    ((horizon_exterior_bridge_state_analytic p ell hell s).mono inter_subset_left) hL
    horizon_exterior_bridge_left_domain_convex.isPreconnected
    (a:=(-1:ℝ)) (r:=(1/2:ℝ)) (by
      refine ⟨horizon_exterior_bridge_strip_zero,?_⟩
      norm_num)
    (by norm_num) (fun x hx => ?_)
  · exact hh hX
  · have hx0 : x<0 := by rw [abs_lt] at hx; linarith [hx.2]
    have hr := horizon_exterior_state_left_real_rows p ell hell s hs hx0
    rw [horizon_exterior_bridge_canonical_rows]
    exact Prod.ext hr.1.symm hr.2.symm

theorem horizon_exterior_bridge_matches_right (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} {s : ℂ} (hσ : σ=1 ∨ σ=-1) (hs : s≠0)
    (hd : 0≤(damping s σ).re) {X : ℂ} (hX : X∈horizonExteriorBridgeRightDomain) :
    horizonExteriorBridgeState p ell hell s X=
      (horizonExteriorStateRightH p ell hell σ s X,horizonExteriorStateRightFirst p ell hell σ s X) := by
  let R : ℂ → RadialState := fun Y =>
    (horizonExteriorStateRightH p ell hell σ s Y,horizonExteriorStateRightFirst p ell hell σ s Y)
  have hR : AnalyticOnNhd ℂ R horizonExteriorBridgeRightDomain := by
    apply DifferentiableOn.analyticOnNhd _ horizon_exterior_bridge_right_domain_open
    intro Y hY
    have hh := horizon_exterior_state_right_system p ell hell hσ hs hd hY.2
    exact (hh.1.prodMk hh.2).differentiableAt.differentiableWithinAt
  have hh := horizon_exterior_bridge_real_identity
    ((horizon_exterior_bridge_state_analytic p ell hell s).mono inter_subset_left) hR
    horizon_exterior_bridge_right_domain_convex.isPreconnected
    (a:=(1:ℝ)) (r:=(1/2:ℝ)) (by
      refine ⟨horizon_exterior_bridge_strip_zero,?_⟩
      norm_num [exteriorRightHalfPlane])
    (by norm_num) (fun x hx => ?_)
  · exact hh hX
  · have hx0 : 0<x := by rw [abs_lt] at hx; linarith [hx.1]
    have hr := horizon_exterior_state_right_canonical_rows p ell hell hσ hs hd hx0
    rw [horizon_exterior_bridge_canonical_rows]
    exact Prod.ext hr.1.symm hr.2.symm

end RWZ
