import RWZ.HorizonStateTransportEnergy

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

/-- Moving-anchor distance, with the potential contribution and frequency
clearance kept explicit. It works on BOTH sides of the spatial origin. -/
theorem horizon_state_transport_collar_geometry (s : ℂ) (hs : s ≠ 0) (Q : ℝ)
    (hQ : 0 ≤ Q) (hlarge : 4*Q ≤ ‖s‖) (X : ℝ) :
    |s.re| * |X-(-1/‖s‖)|+Q/(2*‖s‖) ≤ |s.re| * |X|+(9/8:ℝ) := by
  have ht : |X-(-1/‖s‖)| ≤ |X|+(0-(-1/‖s‖)) := by
    have hh : -1/‖s‖ ≤ (0:ℝ) := div_nonpos_of_nonpos_of_nonneg (by norm_num) (norm_nonneg _)
    simpa only [sub_zero,zero_sub,abs_neg,abs_of_nonpos hh] using abs_sub_le X 0 (-1/‖s‖)
  have hm := mul_le_mul_of_nonneg_left ht (abs_nonneg s.re)
  have hg := horizon_state_transport_zero_geometry s hs Q hQ hlarge
  nlinarith

/-- Actual finite-real-X theorem with the explicit primitive cutoff. A
single fixed-mode constant and cutoff work for EVERY finite real X. -/
theorem horizon_state_transport_finite_physical (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ∀ s : ℂ, ‖s‖ = goodRadius n → s.re < 0 →
      horizonStateBoundsCutoff p ell ≤ ‖s‖ → ∀ X : ℝ,
      ‖horizonFloquetCanonicalState p ell hell s s X‖ ≤
        horizonStateTransportZeroConstant K*Real.exp (|s.re| * |X|) := by
  obtain ⟨K,hK,hb⟩ := horizon_state_bounds_physical_collar p ell hell
  refine ⟨K,hK,?_⟩
  intro n s hs hre hlarge X
  have hs0 := horizon_arc_circle_nonzero n s hs
  have ht := horizon_state_transport_physical_norm p ell hell s hs0 (-1/‖s‖) X
  have hQ : 4*potentialMass (physicalPotential p ell) ≤ ‖s‖ :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans hlarge
  have hg := horizon_state_transport_collar_geometry s hs0 (potentialMass (physicalPotential p ell))
    (integral_nonneg fun t => abs_nonneg _) hQ X
  apply ht.trans
  calc
    _ ≤ (sqrt 2*horizonStateBoundsConstant K)*Real.exp (|s.re| * |X|+9/8) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hb n s hs hre hlarge) (sqrt_nonneg _))
        (Real.exp_le_exp.mpr hg) (Real.exp_pos _).le
        (mul_nonneg (sqrt_nonneg _) (horizon_state_bounds_constant_positive K).le)
    _ = _ := by rw [Real.exp_add]; unfold horizonStateTransportZeroConstant; ring

/-- No state estimate, ODE, normalization, endpoint identity or matching
bound is a premise. Strict lower-bank domain only, with an automatic cutoff. -/
theorem horizon_state_transport_finite_eventual (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∃ J0 : ℕ, ∀ n : ℕ, J0 ≤ n →
      ∀ s : ℂ, ‖s‖ = goodRadius n → s.re < 0 → ∀ X : ℝ,
        ‖horizonFloquetCanonicalState p ell hell s s X‖ ≤ C*Real.exp (|s.re| * |X|) := by
  obtain ⟨K,hK,hb⟩ := horizon_state_transport_finite_physical p ell hell
  obtain ⟨J0,hJ⟩ := Filter.eventually_atTop.mp
    (good_radius_atTop.eventually_ge_atTop (horizonStateBoundsCutoff p ell))
  refine ⟨horizonStateTransportZeroConstant K,horizon_state_transport_zero_constant_positive K,J0,?_⟩
  intro n hn s hs hre X
  exact hb n s hs hre (by rw [hs]; exact hJ n hn) X

theorem horizon_state_transport_finite_rows (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∃ J0 : ℕ, ∀ n : ℕ, J0 ≤ n →
      ∀ s : ℂ, ‖s‖ = goodRadius n → s.re < 0 → ∀ X : ℝ,
        ‖canonicalHorizon (horizonArcExpansion p ell hell) s X‖ ≤ C*Real.exp (|s.re| * |X|) ∧
        ‖deriv (canonicalHorizon (horizonArcExpansion p ell hell) s) X/s‖ ≤ C*Real.exp (|s.re| * |X|) := by
  obtain ⟨C,hC,J0,hb⟩ := horizon_state_transport_finite_eventual p ell hell
  refine ⟨C,hC,J0,?_⟩
  intro n hn s hs hre X
  have ht := hb n hn s hs hre X
  exact ⟨(norm_fst_le (horizonFloquetCanonicalState p ell hell s s X)).trans ht,
    (norm_snd_le (horizonFloquetCanonicalState p ell hell s s X)).trans ht⟩

/-- Uniformity on any fixed compact real interval follows from the same C. -/
theorem horizon_state_transport_compact_interval (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∃ J0 : ℕ, ∀ n : ℕ, J0 ≤ n →
      ∀ s : ℂ, ‖s‖ = goodRadius n → s.re < 0 → ∀ B : ℝ, 0 ≤ B →
      ∀ X : ℝ, |X| ≤ B → ‖horizonFloquetCanonicalState p ell hell s s X‖ ≤
        C*Real.exp (|s.re| * B) := by
  obtain ⟨C,hC,J0,hb⟩ := horizon_state_transport_finite_eventual p ell hell
  refine ⟨C,hC,J0,?_⟩
  intro n hn s hs hre B hB X hX
  exact (hb n hn s hs hre X).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hX (abs_nonneg _))) hC.le)

end RWZ
