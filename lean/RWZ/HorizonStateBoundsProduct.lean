import RWZ.HorizonStateBoundsCompanion
import RWZ.HorizonStateBoundsGap
import RWZ.HorizonMonodromyProjector

namespace RWZ
open Real Complex Set Filter
open scoped Topology

/-- Scalar cancellation of the common exponential scale. -/
theorem horizon_state_bounds_ratio (A E P M G : ℝ) (hA : 0 ≤ A) (hE : 0 < E)
    (hP : P ≤ A*E) (hM : M ≤ E) (hG : E/2 ≤ G) :
    2*(P+M)/G ≤ 4*(A+1) := by
  have hg : 0 < G := (half_pos hE).trans_le hG
  apply (div_le_iff₀ hg).mpr
  calc
    _ ≤ 2*((A+1)*E) := by linarith
    _ = 4*(A+1)*(E/2) := by ring
    _ ≤ 4*(A+1)*G := mul_le_mul_of_nonneg_left hG (by positivity)

/-- Product of the TWO ACTUAL normalized canonical states. The only
primitive extra bound is the independently proved actual operator collar;
the next physical theorem discharges that bound uniformly. -/
theorem horizon_state_bounds_actual_product (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (n : ℕ) (s : ℂ) (hs : ‖s‖ = goodRadius n) (hre : s.re < 0)
    (hgap : 48*Real.pi*(Real.log 2/(4*Real.pi))^2 ≤ goodRadius n)
    (K : ℝ) (hP : ‖horizonMonodromyOperator p ell (1/‖s‖) s‖ ≤
      sqrt 2*Real.exp (2*Real.pi*|s.im|+K/2)) :
    ‖horizonFloquetCanonicalState p ell hell s s (-1/‖s‖)‖*
      ‖horizonFloquetCanonicalState p ell hell s (-s) (-1/‖s‖)‖ ≤
        4*(sqrt 2*Real.exp (K/2)+1) := by
  have hs0 := horizon_arc_circle_nonzero n s hs
  have hnon := horizon_arc_circle_nonresonant n s hs
  have hh : 0 < 1/‖s‖ := one_div_pos.mpr (norm_pos_iff.mpr hs0)
  let H := horizonFloquetCanonicalState p ell hell s s (-1/‖s‖)
  let J := horizonFloquetCanonicalState p ell hell s (-s) (-1/‖s‖)
  have hd : horizonStateDet H J = -2 :=
    horizon_floquet_canonical_determinant p ell hell s hs0 hnon.1 hnon.2 _
  have hH : horizonMonodromyOperator p ell (1/‖s‖) s H = horizonFloquetMultiplier s • H := by
    simpa only [H,neg_div] using horizon_floquet_eigenstate_plus p ell hell s hs0 hnon.1 (1/‖s‖) hh
  have hJ : horizonMonodromyOperator p ell (1/‖s‖) s J = horizonFloquetMultiplier (-s) • J := by
    simpa only [J,neg_div] using horizon_floquet_eigenstate_minus p ell hell s hs0 hnon.2 (1/‖s‖) hh
  have hp := horizon_state_projector_product (horizonMonodromyOperator p ell (1/‖s‖) s)
    H J (horizonFloquetMultiplier s) (horizonFloquetMultiplier (-s))
    (by rw [hd]; norm_num) (horizon_state_bounds_multiplier_gap_nonzero n s hs hre.le hgap) hH hJ
  have hdetnorm : ‖horizonStateDet H J‖ = 2 := by rw [hd]; norm_num
  rw [hdetnorm] at hp
  apply hp.trans
  apply horizon_state_bounds_ratio (sqrt 2*Real.exp (K/2)) (Real.exp (2*Real.pi*|s.im|)) _ _ _
    (by positivity) (Real.exp_pos _) _ (horizon_state_bounds_multiplier_norm s)
    (by simpa only [div_eq_mul_inv,mul_comm,one_mul] using horizon_state_bounds_multiplier_gap n s hs hre.le hgap)
  apply hP.trans_eq
  rw [Real.exp_add]
  ring

/-- Actual physical product bound, with no assumed norm or state estimate. -/
theorem horizon_state_bounds_physical_product (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, ∀ s : ℂ, ‖s‖ = goodRadius n → s.re < 0 →
      1 ≤ ‖s‖ → 48*Real.pi*(Real.log 2/(4*Real.pi))^2 ≤ goodRadius n →
      ‖horizonFloquetCanonicalState p ell hell s s (-1/‖s‖)‖*
        ‖horizonFloquetCanonicalState p ell hell s (-s) (-1/‖s‖)‖ ≤
          4*(sqrt 2*Real.exp (K/2)+1) := by
  obtain ⟨K,hK,hP⟩ := horizon_monodromy_frequency_collar p ell hell
  exact ⟨K,hK,fun n s hs hre hR hg =>
    horizon_state_bounds_actual_product p ell hell n s hs hre hg K (hP s hR)⟩

end RWZ
