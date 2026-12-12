import RWZ.HorizonDiskBoundsGap
import RWZ.HorizonStateBounds
import RWZ.HorizonStateTransport

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

noncomputable def horizonDiskCollarConstant (K B : ℝ) : ℝ :=
  horizonStateBoundsConstant K*Real.exp (2*Real.pi*B)

noncomputable def horizonDiskStateConstant (K B : ℝ) : ℝ :=
  sqrt 2*horizonDiskCollarConstant K B*Real.exp (9/8)

theorem horizon_disk_bounds_constants_positive (K B : ℝ) :
    0 < horizonDiskCollarConstant K B ∧ 0 < horizonDiskStateConstant K B := by
  have hc : 0 < horizonDiskCollarConstant K B :=
    mul_pos (horizon_state_bounds_constant_positive K) (Real.exp_pos _)
  exact ⟨hc,mul_pos (mul_pos (sqrt_pos.2 (by norm_num)) hc) (Real.exp_pos _)⟩

/-- Actual physical eigenstate product on a primitive sine-gap strip.
No circle, canonical state bound, or desired operator norm is a premise. -/
theorem horizon_disk_bounds_physical_product (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (B : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, 1 ≤ ‖s‖ →
      (1/4:ℝ) ≤ |Real.sin (2*Real.pi*s.re)| → |s.im| ≤ B →
      ‖horizonFloquetCanonicalState p ell hell s s (-1/‖s‖)‖*
        ‖horizonFloquetCanonicalState p ell hell s (-s) (-1/‖s‖)‖ ≤
          4*(sqrt 2*Real.exp (K/2)+1)*Real.exp (2*Real.pi*B) := by
  obtain ⟨K,hK,hP⟩ := horizon_monodromy_frequency_collar p ell hell
  refine ⟨K,hK,?_⟩
  intro s hR hsin him
  have hs0 : s ≠ 0 := norm_pos_iff.mp (by linarith)
  have hsn : Real.sin (2*Real.pi*s.re) ≠ 0 := by intro he; rw [he,abs_zero] at hsin; norm_num at hsin
  have hnon := horizon_disk_bounds_sine_nonresonant s hsn
  have hh : 0 < 1/‖s‖ := one_div_pos.mpr (norm_pos_iff.mpr hs0)
  let H := horizonFloquetCanonicalState p ell hell s s (-1/‖s‖)
  let J := horizonFloquetCanonicalState p ell hell s (-s) (-1/‖s‖)
  have hd : horizonStateDet H J = -2 :=
    horizon_floquet_canonical_determinant p ell hell s hs0 hnon.2.1 hnon.2.2 _
  have hH : horizonMonodromyOperator p ell (1/‖s‖) s H = horizonFloquetMultiplier s • H := by
    simpa only [H,neg_div] using horizon_floquet_eigenstate_plus p ell hell s hs0 hnon.2.1 (1/‖s‖) hh
  have hJ : horizonMonodromyOperator p ell (1/‖s‖) s J = horizonFloquetMultiplier (-s) • J := by
    simpa only [J,neg_div] using horizon_floquet_eigenstate_minus p ell hell s hs0 hnon.2.2 (1/‖s‖) hh
  have hg : (1/2:ℝ) ≤ ‖horizonFloquetMultiplier s-horizonFloquetMultiplier (-s)‖ :=
    (by linarith : (1/2:ℝ) ≤ 2*|Real.sin (2*Real.pi*s.re)|).trans
      (horizon_disk_bounds_multiplier_sine s)
  have hg0 : 0 < ‖horizonFloquetMultiplier s-horizonFloquetMultiplier (-s)‖ := by linarith
  have hp := horizon_state_projector_product (horizonMonodromyOperator p ell (1/‖s‖) s)
    H J (horizonFloquetMultiplier s) (horizonFloquetMultiplier (-s))
    (by rw [hd]; norm_num) (norm_pos_iff.mp hg0) hH hJ
  have hd2 : ‖horizonStateDet H J‖ = 2 := by rw [hd]; norm_num
  rw [hd2] at hp
  let E := Real.exp (2*Real.pi*B)
  let A := sqrt 2*Real.exp (K/2)
  have hE : 0 < E := Real.exp_pos _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hPB : ‖horizonMonodromyOperator p ell (1/‖s‖) s‖ ≤ A*E := by
    apply (hP s hR).trans
    calc
      _ ≤ sqrt 2*Real.exp (2*Real.pi*B+K/2) := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) (sqrt_nonneg _)
      _ = A*E := by dsimp [A,E]; rw [Real.exp_add]; ring
  have hMB : ‖horizonFloquetMultiplier (-s)‖ ≤ E :=
    (horizon_state_bounds_multiplier_norm s).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left him (by positivity)))
  apply hp.trans
  apply (div_le_iff₀ hg0).mpr
  have hg' := mul_le_mul_of_nonneg_left hg
    (show 0 ≤ 4*(A+1)*E by positivity)
  change 2*(‖horizonMonodromyOperator p ell (1/‖s‖) s‖+‖horizonFloquetMultiplier (-s)‖) ≤
    4*(A+1)*E*‖horizonFloquetMultiplier s-horizonFloquetMultiplier (-s)‖
  nlinarith

/-- Actual lower-half physical collar, with genuine companion normalization
and all primitive state/operator estimates discharged. -/
theorem horizon_disk_bounds_physical_collar (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (B : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, s.re < 0 → 1 ≤ ‖s‖ →
      4*potentialMass (physicalPotential p ell) ≤ ‖s‖ →
      (1/4:ℝ) ≤ |Real.sin (2*Real.pi*s.re)| → |s.im| ≤ B →
      ‖horizonFloquetCanonicalState p ell hell s s (-1/‖s‖)‖ ≤ horizonDiskCollarConstant K B := by
  obtain ⟨K,hK,hp⟩ := horizon_disk_bounds_physical_product p ell hell B
  refine ⟨K,hK,?_⟩
  intro s hre hR hQ hsin him
  have hj := horizon_state_bounds_companion_norm p ell hell s hre hQ
  have ht := (mul_le_mul_of_nonneg_left hj
    (norm_nonneg (horizonFloquetCanonicalState p ell hell s s (-1/‖s‖)))).trans
    (hp s hR hsin him)
  unfold horizonDiskCollarConstant horizonStateBoundsConstant
  have he : 8*(sqrt 2*Real.exp (K/2)+1)/Real.exp (-1)*Real.exp (2*Real.pi*B) =
      (8*(sqrt 2*Real.exp (K/2)+1)*Real.exp (2*Real.pi*B))/Real.exp (-1) := by ring
  rw [he]
  apply (le_div_iff₀ (Real.exp_pos (-1))).mpr
  linarith

/-- At FIXED real X, the collar bound is transported by the actual ODE.
No frequency holomorphy of the moving anchor is claimed. -/
theorem horizon_disk_bounds_physical_finite (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (B : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, s.re < 0 → 1 ≤ ‖s‖ →
      4*potentialMass (physicalPotential p ell) ≤ ‖s‖ →
      (1/4:ℝ) ≤ |Real.sin (2*Real.pi*s.re)| → |s.im| ≤ B → ∀ X : ℝ,
      ‖horizonFloquetCanonicalState p ell hell s s X‖ ≤
        horizonDiskStateConstant K B*Real.exp (|s.re| * |X|) := by
  obtain ⟨K,hK,hb⟩ := horizon_disk_bounds_physical_collar p ell hell B
  refine ⟨K,hK,?_⟩
  intro s hre hR hQ hsin him X
  have hs : s ≠ 0 := norm_pos_iff.mp (by linarith)
  have ht := horizon_state_transport_physical_norm p ell hell s hs (-1/‖s‖) X
  have hg := horizon_state_transport_collar_geometry s hs (potentialMass (physicalPotential p ell))
    (integral_nonneg fun t => abs_nonneg _) hQ X
  apply ht.trans
  calc
    _ ≤ (sqrt 2*horizonDiskCollarConstant K B)*Real.exp (|s.re| * |X|+9/8) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hb s hre hR hQ hsin him) (sqrt_nonneg _))
        (Real.exp_le_exp.mpr hg) (Real.exp_pos _).le
        (mul_nonneg (sqrt_nonneg _) (horizon_disk_bounds_constants_positive K B).1.le)
    _ = _ := by rw [Real.exp_add]; unfold horizonDiskStateConstant; ring

end RWZ
