import RWZ.JostCircleBoundsClosed

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

/-- The physical pole lattice is separated on EVERY complete shifted circle. -/
theorem jost_circle_bounds_pole_clearance (j : ℕ) (s : ℂ) (hs : ‖s‖ = goodRadius j) :
    s ≠ 0 ∧ HorizonNonresonant s ∧ HorizonNonresonant (-s) :=
  ⟨horizon_arc_circle_nonzero j s hs,(horizon_arc_circle_nonresonant j s hs).1,
    (horizon_arc_circle_nonresonant j s hs).2⟩

/-- ACTUAL canonical H on the ENTIRE common circles, including the real-k
endpoints and upper angles. Same C,J0 for all finite real X. -/
theorem jost_circle_bounds_horizon (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∃ J0 : ℕ, ∀ j : ℕ, J0 ≤ j →
      ∀ s : ℂ, ‖s‖ = goodRadius j → ∀ X : ℝ,
        ‖horizonFloquetCanonicalState p ell hell s s X‖ ≤ C*Real.exp (|s.re| * |X|) := by
  obtain ⟨D,hD,Jd,hd⟩ := horizon_state_transport_finite_eventual p ell hell
  let Q := potentialMass (physicalPotential p ell)
  let B := jostCircleHorizonUpperConstant Q
  have hQ : 0 ≤ Q := integral_nonneg fun t => abs_nonneg _
  have hB : 0 < B := by dsimp [B,jostCircleHorizonUpperConstant]; positivity
  obtain ⟨J1,hJ1⟩ := Filter.eventually_atTop.mp (good_radius_atTop.eventually_ge_atTop (1:ℝ))
  refine ⟨D+B,by linarith,max Jd J1,?_⟩
  intro j hj s hs X
  have hjd : Jd ≤ j := (le_max_left _ _).trans hj
  have hj1 : J1 ≤ j := (le_max_right _ _).trans hj
  by_cases hre : s.re < 0
  · exact (hd j hjd s hs hre X).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · have hR : 1 ≤ ‖s‖ := by rw [hs]; exact hJ1 j hj1
    have hb := jost_circle_bounds_closed_horizon p ell hell s (le_of_not_gt hre) hR X
    exact hb.trans ((mul_le_mul_of_nonneg_left (jost_circle_bounds_exponential_geometry s X) hB.le).trans
      (mul_le_mul_of_nonneg_right (by linarith : B ≤ D+B) (Real.exp_pos _).le))

theorem jost_circle_bounds_horizon_rows (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∃ J0 : ℕ, ∀ j : ℕ, J0 ≤ j →
      ∀ s : ℂ, ‖s‖ = goodRadius j → ∀ X : ℝ,
        ‖canonicalHorizon (horizonArcExpansion p ell hell) s X‖ ≤ C*Real.exp (|s.re| * |X|) ∧
        ‖deriv (canonicalHorizon (horizonArcExpansion p ell hell) s) X/s‖ ≤ C*Real.exp (|s.re| * |X|) := by
  obtain ⟨C,hC,J0,hb⟩ := jost_circle_bounds_horizon p ell hell
  refine ⟨C,hC,J0,?_⟩
  intro j hj s hs X
  have ht := hb j hj s hs X
  exact ⟨(norm_fst_le (horizonFloquetCanonicalState p ell hell s s X)).trans ht,
    (norm_snd_le (horizonFloquetCanonicalState p ell hell s s X)).trans ht⟩

end RWZ
