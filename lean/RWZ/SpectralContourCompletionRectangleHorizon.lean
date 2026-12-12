import RWZ.SpectralContourCompletionRectangleFrequency

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory
open scoped Topology

/-- TWO genuinely normalized canonical columns and their actual
determinant control the product. Rectangle geometry supplies the gap;
neither a desired state normalization nor a circle premise is used. -/
theorem rectangle_horizon_product (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ∃ K : ℝ,0<K ∧ ∀ (n : ℕ) (s : ℂ),RectangleFrequency n s → s.re<0 →
      1≤‖s‖ → Real.log 2/(4*Real.pi)≤goodRadius n →
      ‖horizonFloquetCanonicalState p ell hell s s (-1/‖s‖)‖*
        ‖horizonFloquetCanonicalState p ell hell s (-s) (-1/‖s‖)‖≤
          4*(sqrt 2*Real.exp (K/2)+1) := by
  obtain ⟨K,hK,hP⟩ := horizon_monodromy_frequency_collar p ell hell
  refine ⟨K,hK,?_⟩
  intro n s hrect hre hR hlarge
  have hs0 := rectangle_frequency_nonzero n hrect
  have hnon := rectangle_frequency_nonresonant n hrect
  have hh : 0<1/‖s‖ := one_div_pos.mpr (norm_pos_iff.mpr hs0)
  let H := horizonFloquetCanonicalState p ell hell s s (-1/‖s‖)
  let J := horizonFloquetCanonicalState p ell hell s (-s) (-1/‖s‖)
  have hd : horizonStateDet H J= -2 :=
    horizon_floquet_canonical_determinant p ell hell s hs0 hnon.1 hnon.2 _
  have hH : horizonMonodromyOperator p ell (1/‖s‖) s H=horizonFloquetMultiplier s • H := by
    simpa only [H,neg_div] using horizon_floquet_eigenstate_plus p ell hell s hs0 hnon.1 (1/‖s‖) hh
  have hJ : horizonMonodromyOperator p ell (1/‖s‖) s J=horizonFloquetMultiplier (-s) • J := by
    simpa only [J,neg_div] using horizon_floquet_eigenstate_minus p ell hell s hs0 hnon.2 (1/‖s‖) hh
  have hp := horizon_state_projector_product (horizonMonodromyOperator p ell (1/‖s‖) s)
    H J (horizonFloquetMultiplier s) (horizonFloquetMultiplier (-s))
    (by rw [hd];norm_num) (rectangle_frequency_gap_nonzero n hrect hlarge) hH hJ
  have hdet : ‖horizonStateDet H J‖=2 := by rw [hd];norm_num
  rw [hdet] at hp
  apply hp.trans
  apply horizon_state_bounds_ratio (sqrt 2*Real.exp (K/2)) (Real.exp (2*Real.pi*|s.im|)) _ _ _
    (by positivity) (Real.exp_pos _) _ (horizon_state_bounds_multiplier_norm s)
    (by simpa only [div_eq_mul_inv,mul_comm,one_mul] using rectangle_frequency_gap n hrect hlarge)
  apply (hP s hR).trans_eq
  rw [Real.exp_add]
  ring

/-- Actual horizon collar on the rectangle, with the genuine UHP
companion lower bound. The constant works for both frequency directions. -/
theorem rectangle_horizon_collar (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    ∃ K : ℝ,0<K ∧ ∀ (n : ℕ) (s : ℂ),RectangleFrequency n s → s.re<0 →
      max 1 (4*potentialMass (physicalPotential p ell))≤‖s‖ →
      Real.log 2/(4*Real.pi)≤goodRadius n →
      ‖horizonFloquetCanonicalState p ell hell s s (-1/‖s‖)‖≤horizonStateBoundsConstant K := by
  obtain ⟨K,hK,hprod⟩ := rectangle_horizon_product p ell hell
  refine ⟨K,hK,?_⟩
  intro n s hrect hre hR hlarge
  have hp := hprod n s hrect hre ((le_max_left _ _).trans hR) hlarge
  have hj := horizon_state_bounds_companion_norm p ell hell s hre ((le_max_right _ _).trans hR)
  have hh := (mul_le_mul_of_nonneg_left hj
    (norm_nonneg (horizonFloquetCanonicalState p ell hell s s (-1/‖s‖)))).trans hp
  apply (le_div_iff₀ (Real.exp_pos (-1))).mpr
  linarith

end RWZ.SpectralContourCompletion
