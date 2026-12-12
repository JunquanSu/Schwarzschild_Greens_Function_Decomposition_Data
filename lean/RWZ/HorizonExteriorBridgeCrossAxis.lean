import RWZ.HorizonExteriorBridgeMatching
import RWZ.HorizonExteriorBridgeODE

/-! Actual cross-axis continuation at EVERY point of the strict open
strip. Physical entry limits at ±i*pi and horizon loops are separate. -/
namespace RWZ
open Real Complex Set Filter Metric ExteriorJost
open scoped Topology

theorem horizon_exterior_bridge_actual_cross_axis (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} {s : ℂ} (hσ : σ=1 ∨ σ=-1) (hs0 : s≠0)
    (hs : HorizonNonresonant s) (hd : 0≤(damping s σ).re)
    {y : ℝ} (hy : y∈Ioo (-Real.pi) Real.pi) :
    ∃ r : ℝ, 0<r ∧ Metric.ball ((y:ℂ)*Complex.I) r⊆horizonExteriorStateStrip ∧
      AnalyticOnNhd ℂ (horizonExteriorBridgeState p ell hell s) (Metric.ball ((y:ℂ)*Complex.I) r) ∧
      ∀ X∈Metric.ball ((y:ℂ)*Complex.I) r,
        HasDerivAt (horizonExteriorBridgeState p ell hell s)
          ((horizonExteriorBridgeState p ell hell s X).2,
           (s^2+horizonExteriorStateQ p ell X)*(horizonExteriorBridgeState p ell hell s X).1) X ∧
        (X.re<0 → horizonExteriorBridgeState p ell hell s X=
          (horizonExteriorStateLeftH p ell hell s X,horizonExteriorStateLeftFirst p ell hell s X)) ∧
        (0<X.re → horizonExteriorBridgeState p ell hell s X=
          (horizonExteriorStateRightH p ell hell σ s X,horizonExteriorStateRightFirst p ell hell σ s X)) := by
  have hcenter : (y:ℂ)*Complex.I∈horizonExteriorStateStrip := by simpa [horizonExteriorStateStrip] using hy
  obtain ⟨r,hr,hball⟩ := complex_horizon_buffered_ball horizon_exterior_state_strip_open hcenter
  have hsub : Metric.ball ((y:ℂ)*Complex.I) r⊆horizonExteriorStateStrip :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hball
  refine ⟨r,hr,hsub,(horizon_exterior_bridge_state_analytic p ell hell s).mono hsub,?_⟩
  intro X hX
  refine ⟨horizon_exterior_bridge_state_ode p ell hell s (hsub hX),?_,?_⟩
  · intro hl
    exact horizon_exterior_bridge_matches_left p ell hell s hs ⟨hsub hX,hl⟩
  · intro hright
    exact horizon_exterior_bridge_matches_right p ell hell hσ hs0 hd ⟨hsub hX,hright⟩

end RWZ
