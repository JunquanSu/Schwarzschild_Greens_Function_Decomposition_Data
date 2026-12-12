import RWZ.ExteriorCriticalReturnEndpoint

/-! Actual RIGHT principal-exterior return facade. The potential/mass,
whole-disk family, actual terminal seed, linear-mass reciprocal-mode errors
and both real-collar plane-coordinate rates are constructed in these leaves.
No horizon/exterior gluing or generic desired matching premise is imported.
Actual physical cut-strength asymptotics is the next separate consumer. -/
namespace RWZ.ExteriorCriticalReturn
open Real Complex Set Filter Metric
open scoped Topology

theorem actual_right_return_ready (ell : ℕ) (hell : 2 ≤ ell)
    {a B : ℝ} (ha : 0 < a) (hB : max ExteriorCollar.farHeight (Real.pi+2) < B) :
    ∃ R0 C : ℝ, 0 < R0 ∧ 0 < C ∧ ∀ R : ℝ, R0 ≤ R →
      AnalyticOnNhd ℂ (outgoingPlane ell a R B) (closedBall (-(R:ℂ)) a) ∧
      AnalyticOnNhd ℂ (incomingPlane ell a R B) (closedBall (-(R:ℂ)) a) ∧
      ∀ s : ℂ, ‖s+(R:ℂ)‖ ≤ a →
        ‖outgoingPlane ell a R B s-1‖ ≤ C/sqrt R ∧
        ‖incomingPlane ell a R B s-2*Complex.I*Complex.exp (-(2*s*(Complex.I*(Real.pi:ℂ))))‖ ≤ C/sqrt R := by
  obtain ⟨R0,C,hR0,hC,hb⟩ := return_actual_plane_rates ell hell ha hB
  refine ⟨max R0 (8*(a+1)),C,lt_of_lt_of_le hR0 (le_max_left _ _),hC,?_⟩
  intro R hR
  have hr := (le_max_right _ _).trans hR
  have hhol := return_plane_analytic ell hell ha hr (lt_of_le_of_lt (le_max_left _ _) hB)
  exact ⟨hhol.1,hhol.2,hb R ((le_max_left _ _).trans hR)⟩

end RWZ.ExteriorCriticalReturn
