import RWZ.HorizonRadialCompanionIncoming

namespace RWZ.HorizonRadialCompanion
open Set Filter Metric Complex
open scoped Topology

theorem actual_gauge_nonzero_disk (L : ℝ) (s : ℂ) :
    ∃δ : ℝ,0<δ ∧ δ≤radius ∧ ∀q : ℂ,‖q‖<δ→gaugeValue L s q≠0 := by
  have h0 : (0:ℂ)∈ball 0 radius := mem_ball_zero_iff.mpr (by simpa using radius_positive)
  have hn := (gauge_value_analytic L s 0 h0).continuousAt.eventually_ne
    (show gaugeValue L s 0≠0 by rw [actual_gauge_value_zero];exact Complex.exp_ne_zero s)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨min δ radius,lt_min hδ radius_positive,min_le_right _ _,fun q hq=>?_⟩
  exact hball (mem_ball_zero_iff.mpr (hq.trans_le (min_le_left _ _)))

/-- An actual nonzero source-companion value on every sufficiently near
positive radial horizon anchor; no supplied nonzero/mass/solution premise. -/
theorem actual_source_companion_nonzero_near_horizon (ell : ℕ) (hell : 2≤ell) {N : ℕ} (hN : 0<N) :
    ∃δ : ℝ,0<δ ∧ δ≤radius ∧ ∀q : ℝ,0<q→q<δ→
      (ContinuedUP.incoming .axial ell hell ((N:ℂ)/2)).value (realCoordinate q)≠0 := by
  obtain ⟨δ,hδ,hcap,hu⟩ := actual_gauge_nonzero_disk (multipoleL ell) ((N:ℂ)/2)
  refine ⟨δ,hδ,hcap,fun q hq hr=>?_⟩
  rw [(actual_source_companion_radial_rows ell hell hN hq (hr.trans_le hcap)).1]
  apply mul_ne_zero (Complex.exp_ne_zero _)
  exact hu (q:ℂ) (by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq] using hr)

end RWZ.HorizonRadialCompanion
