import RWZ.RegularizedIncidenceQuadrantAlgebra
import RWZ.RegularizedIncidenceQuadrantLocal

namespace RWZ.RegularizedIncidenceQuadrant
open Set Filter Metric ExteriorJost PhysicalIncidenceProjector
open scoped Topology

/-- Uniform ACTUAL regularized incidence on every sufficiently large
common good circle. Only upper column bounds are used; no lower W. -/
theorem actual_good_circle_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∃ J0 : ℕ, ∀ j : ℕ, J0 ≤ j → ∀ s : ℂ,
      ‖s‖=goodRadius j → s.im ≤ 0 → ‖valueS p ell hell s‖ ≤ C := by
  obtain ⟨H,hH,JH,hbH⟩ := jost_circle_bounds_horizon_rows p ell hell
  obtain ⟨U,hU,hbU⟩ := jost_circle_bounds_UP_physical p ell hell
  obtain ⟨J1,hJ1⟩ := Filter.eventually_atTop.mp (good_radius_atTop.eventually_ge_atTop (1:ℝ))
  refine ⟨2*(H*U),by positivity,max JH J1,?_⟩
  intro j hj s hs him
  have hjH : JH ≤ j := (le_max_left _ _).trans hj
  have hj1 : J1 ≤ j := (le_max_right _ _).trans hj
  have hR : 1 ≤ ‖s‖ := by rw [hs]; exact hJ1 j hj1
  have hs0 : s ≠ 0 := norm_pos_iff.mp (by linarith)
  have hd : 0 ≤ (damping s 1).re := by rw [damping_plus]; linarith
  have hh := hbH j hjH s hs 0
  have hu := hbU s hR 1 (Or.inl rfl) hd 0
  simp only [abs_zero,mul_zero,Real.exp_zero,mul_one] at hh hu
  have hu0 := (norm_fst_le (jostCircleUPState p ell 1 s 0)).trans hu
  have hu1 := (norm_snd_le (jostCircleUPState p ell 1 s 0)).trans hu
  change ‖ContinuedUP.value p ell 1 s 0‖ ≤ U at hu0
  change ‖ContinuedUP.first p ell 1 s 0/s‖ ≤ U at hu1
  have hu2 : ‖ContinuedUP.first p ell 1 s 0/(-s)‖ ≤ U := by simpa only [norm_div,norm_neg] using hu1
  have hA : ‖PhysicalIncidence.Ainc p ell hell 1 s‖ ≤ H*U := by
    rw [actual_pairing p ell hell hs0]
    exact PhysicalIncidenceDisk.pairing_bound hH.le hh.1 hh.2 hu0 hu2
  rw [valueS_eq_raw_nonresonant p ell hell him hs0 (good_circle_horizon_nonresonant j hs),rawS,norm_mul]
  exact mul_le_mul (factor_norm_le_two him) hA (norm_nonneg _) (by norm_num)

theorem actual_fourth_good_circle_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∃ J0 : ℕ, ∀ j : ℕ, J0 ≤ j → ∀ k : ℂ,
      ‖k‖=goodRadius j → 0 ≤ k.re → k.im ≤ 0 → ‖value p ell hell k‖ ≤ C := by
  obtain ⟨C,hC,J0,hb⟩ := actual_good_circle_bound p ell hell
  refine ⟨C,hC,J0,?_⟩
  intro j hj k hk hre _
  apply hb j hj (-Complex.I*k)
  · simpa only [norm_mul,norm_neg,Complex.norm_I,one_mul] using hk
  · simpa [Complex.mul_im] using neg_nonpos.mpr hre

end RWZ.RegularizedIncidenceQuadrant
