import RWZ.HorizonExteriorBridgeIdentity

/-! Complex endpoint ODE of the constructed state, derived from its actual
real canonical dictionary and the analytic identity principle. -/
namespace RWZ
open Real Complex Set Filter Metric
open scoped Topology

theorem horizon_exterior_bridge_rhs_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell) (s : ℂ) :
    AnalyticOnNhd ℂ (fun X =>
      ((horizonExteriorBridgeState p ell hell s X).2,
       (s^2+horizonExteriorStateQ p ell X)*(horizonExteriorBridgeState p ell hell s X).1))
      horizonExteriorStateStrip := by
  intro X hX
  have hS := horizon_exterior_bridge_state_analytic p ell hell s X hX
  have h1 : AnalyticAt ℂ (fun Y => (horizonExteriorBridgeState p ell hell s Y).1) X :=
    analyticAt_fst.comp hS
  have h2 : AnalyticAt ℂ (fun Y => (horizonExteriorBridgeState p ell hell s Y).2) X :=
    analyticAt_snd.comp hS
  exact h2.prod ((analyticAt_const.add (horizon_exterior_state_q_analytic p ell hell X hX)).mul h1)

theorem horizon_exterior_bridge_deriv_real (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (s : ℂ) (x : ℝ) :
    deriv (horizonExteriorBridgeState p ell hell s) (x:ℂ)=
      ((horizonExteriorBridgeState p ell hell s (x:ℂ)).2,
       (s^2+horizonExteriorStateQ p ell (x:ℂ))*(horizonExteriorBridgeState p ell hell s (x:ℂ)).1) := by
  have hx : (x:ℂ)∈horizonExteriorStateStrip := horizon_exterior_bridge_strip_zero
  have hd0 := (horizon_exterior_bridge_state_analytic p ell hell s _ hx).differentiableAt.hasDerivAt
  have hd : HasDerivAt (fun y : ℝ => horizonExteriorBridgeState p ell hell s (y:ℂ))
      (deriv (horizonExteriorBridgeState p ell hell s) (x:ℂ)) x := by
    convert (hd0.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x Complex.ofRealCLM.hasDerivAt using 1 <;> simp
  have he : (fun y : ℝ => horizonExteriorBridgeState p ell hell s (y:ℂ))=
      canonicalHorizonState (horizonArcExpansion p ell hell) s :=
    funext (horizon_exterior_bridge_state_real p ell hell s)
  rw [he] at hd
  have hh := hd.unique (horizon_exterior_bridge_canonical_derivative p ell hell s x)
  rw [horizon_exterior_bridge_state_real,horizon_exterior_bridge_q_real p ell hell]
  exact hh

/-- The whole-strip actual constructed two-row complex ODE. No spatial
selection, matching or requested differential equation is a premise. -/
theorem horizon_exterior_bridge_state_ode (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (s : ℂ) {X : ℂ} (hX : X∈horizonExteriorStateStrip) :
    HasDerivAt (horizonExteriorBridgeState p ell hell s)
      ((horizonExteriorBridgeState p ell hell s X).2,
       (s^2+horizonExteriorStateQ p ell X)*(horizonExteriorBridgeState p ell hell s X).1) X := by
  have he := horizon_exterior_bridge_real_identity
    (horizon_exterior_bridge_state_analytic p ell hell s).deriv
    (horizon_exterior_bridge_rhs_analytic p ell hell s)
    horizon_exterior_bridge_strip_convex.isPreconnected
    (a:=(0:ℝ)) (r:=(1:ℝ)) horizon_exterior_bridge_strip_zero (by norm_num)
    (fun x _ => horizon_exterior_bridge_deriv_real p ell hell s x)
  exact (horizon_exterior_bridge_state_analytic p ell hell s X hX).differentiableAt.hasDerivAt.congr_deriv (he hX)

end RWZ
