import RWZ.HorizonStateBoundsProduct

namespace RWZ
open Real Complex Set Filter
open scoped Topology

noncomputable def horizonStateBoundsConstant (K : ℝ) : ℝ :=
  8*(sqrt 2*Real.exp (K/2)+1)/Real.exp (-1)

noncomputable def horizonStateBoundsCutoff (p : Parity) (ell : ℕ) : ℝ :=
  max 1 (max (4*potentialMass (physicalPotential p ell))
    (48*Real.pi*(Real.log 2/(4*Real.pi))^2))

theorem horizon_state_bounds_constant_positive (K : ℝ) : 0 < horizonStateBoundsConstant K := by
  unfold horizonStateBoundsConstant
  positivity

/-- Unconditional actual physical collar bound with an explicit primitive
radial cutoff. K is supplied by the actual integrated monodromy estimate. -/
theorem horizon_state_bounds_physical_collar (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ∀ s : ℂ, ‖s‖ = goodRadius n → s.re < 0 →
      horizonStateBoundsCutoff p ell ≤ ‖s‖ →
      ‖horizonFloquetCanonicalState p ell hell s s (-1/‖s‖)‖ ≤ horizonStateBoundsConstant K := by
  obtain ⟨K,hK,hprod⟩ := horizon_state_bounds_physical_product p ell hell
  refine ⟨K,hK,?_⟩
  intro n s hs hre hlarge
  have hR1 : 1 ≤ ‖s‖ := (le_max_left _ _).trans hlarge
  have hQ : 4*potentialMass (physicalPotential p ell) ≤ ‖s‖ :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans hlarge
  have hg : 48*Real.pi*(Real.log 2/(4*Real.pi))^2 ≤ goodRadius n := by
    rw [←hs]
    exact (le_trans (le_max_right _ _) (le_max_right _ _)).trans hlarge
  have hp := hprod n s hs hre hR1 hg
  have hj := horizon_state_bounds_companion_norm p ell hell s hre hQ
  have hmul := mul_le_mul_of_nonneg_left hj
    (norm_nonneg (horizonFloquetCanonicalState p ell hell s s (-1/‖s‖)))
  have hbound := hmul.trans hp
  apply (le_div_iff₀ (Real.exp_pos (-1))).mpr
  linarith

/-- The primitive cutoff is automatically satisfied on every sufficiently
large shifted circle; no angle or nonresonance premise is left to assume. -/
theorem horizon_state_bounds_eventual_collar (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∃ J0 : ℕ, ∀ n : ℕ, J0 ≤ n →
      ∀ s : ℂ, ‖s‖ = goodRadius n → s.re < 0 →
        ‖horizonFloquetCanonicalState p ell hell s s (-1/‖s‖)‖ ≤ C := by
  obtain ⟨K,hK,hb⟩ := horizon_state_bounds_physical_collar p ell hell
  obtain ⟨J0,hJ⟩ := Filter.eventually_atTop.mp
    (good_radius_atTop.eventually_ge_atTop (horizonStateBoundsCutoff p ell))
  refine ⟨horizonStateBoundsConstant K,horizon_state_bounds_constant_positive K,J0,?_⟩
  intro n hn s hs hre
  exact hb n s hs hre (by rw [hs]; exact hJ n hn)

/-- Both actual rows, with the SAME normalization s, uniformly in all
strict lower-bank angles including either sign of Im(s). -/
theorem horizon_state_bounds_eventual_rows (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ C : ℝ, 0 < C ∧ ∃ J0 : ℕ, ∀ n : ℕ, J0 ≤ n →
      ∀ s : ℂ, ‖s‖ = goodRadius n → s.re < 0 →
        ‖canonicalHorizon (horizonArcExpansion p ell hell) s (-1/‖s‖)‖ ≤ C ∧
        ‖deriv (canonicalHorizon (horizonArcExpansion p ell hell) s) (-1/‖s‖)/s‖ ≤ C := by
  obtain ⟨C,hC,J0,hb⟩ := horizon_state_bounds_eventual_collar p ell hell
  refine ⟨C,hC,J0,?_⟩
  intro n hn s hs hre
  have ht := hb n hn s hs hre
  exact ⟨(norm_fst_le (horizonFloquetCanonicalState p ell hell s s (-1/‖s‖))).trans ht,
    (norm_snd_le (horizonFloquetCanonicalState p ell hell s s (-1/‖s‖))).trans ht⟩

end RWZ
