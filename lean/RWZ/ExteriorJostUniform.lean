import RWZ.ExteriorJostBounds
import RWZ.ExteriorJostODE

namespace RWZ.ExteriorJost
open Set Filter MeasureTheory
open scoped Topology

theorem normalized_second_bound {z : ℂ} {W : ℝ → ℂ}
    (hz : 0 ≤ z.re) (hz0 : z ≠ 0) (hi : Integrable W) (hc : Continuous W) (x : ℝ) :
    ‖envelope W z x+flux W z x/z‖ ≤
      Real.exp (mass W/‖z‖)*(1+mass W/‖z‖) := by
  have hF := envelope_uniform_bound hz hz0 hi hc x
  have hG := (flux_bound hz hz0 hi hc x).trans
    (mul_le_mul_of_nonneg_left (partial_le hi x) (Real.exp_pos _).le)
  calc
    _ ≤ ‖envelope W z x‖+‖flux W z x/z‖ := norm_add_le _ _
    _ = ‖envelope W z x‖+‖flux W z x‖/‖z‖ := by rw [norm_div]
    _ ≤ Real.exp (mass W/‖z‖)+(Real.exp (mass W/‖z‖)*mass W)/‖z‖ :=
      add_le_add hF (div_le_div_of_nonneg_right hG (norm_nonneg _))
    _ = _ := by ring

/-- Actual two-row normalized outgoing-state estimate from the proved
physical C/h mass. No a priori state bound or smallness is assumed. -/
theorem physical_outgoing_state_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h σ : ℝ) (s : ℂ) (t : ℝ),
      0 < h → h ≤ 1 → (σ = 1 ∨ σ = -1) → s ≠ 0 → 0 ≤ (damping s σ).re →
      ‖outgoingJost p ell h σ s t/Complex.exp (-s*exteriorRayPoint h 0 σ t)‖ ≤
        Real.exp (C/(‖s‖*h)) ∧
      ‖outgoingPrime p ell h σ s t/(-s*Complex.exp (-s*exteriorRayPoint h 0 σ t))‖ ≤
        Real.exp (C/(‖s‖*h))*(1+C/(‖s‖*h)) := by
  obtain ⟨K,hK,hb⟩ := physical_total_mass_bound p ell hell
  refine ⟨2*K,by positivity,?_⟩
  intro h σ s t hh hh1 hσ hs hd
  have hz := damping_ne_zero hs hσ
  have hi := ray_potential_integrable p ell hell hh hσ
  have hc := ray_potential_continuous p ell hell hh σ
  have hM : mass (rayPotential p ell h σ)/‖damping s σ‖ ≤ (2*K)/(‖s‖*h) := by
    rw [damping_norm s hσ]
    apply (div_le_div_of_nonneg_right (hb h σ hh hh1 hσ) (norm_nonneg _)).trans_eq
    ring
  have hE := Real.exp_le_exp.mpr hM
  constructor
  · rw [outgoing_value_formula]
    simp only [mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    exact (envelope_uniform_bound hd hz hi hc (-t)).trans hE
  · rw [outgoing_prime_formula p ell h σ t s hs hσ]
    simp only [mul_div_cancel_left₀ _ (mul_ne_zero (neg_ne_zero.mpr hs) (Complex.exp_ne_zero _))]
    exact (normalized_second_bound hd hz hi hc (-t)).trans
      (mul_le_mul hE (add_le_add_left hM 1) (by have := mass_nonneg (rayPotential p ell h σ); positivity)
        (Real.exp_pos _).le)

end RWZ.ExteriorJost
