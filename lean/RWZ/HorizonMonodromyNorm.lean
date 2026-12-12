import RWZ.HorizonMonodromyPhysical

namespace RWZ
open Real Complex

theorem horizon_monodromy_pair_energy (v : RadialState) :
    ‖v‖^2 ≤ horizonLowerEnergy v.1 v.2 ∧ horizonLowerEnergy v.1 v.2 ≤ 2*‖v‖^2 := by
  rw [horizon_lower_energy_norms,Prod.norm_def]
  rcases le_total ‖v.1‖ ‖v.2‖ with h|h
  · rw [max_eq_right h]
    constructor <;> nlinarith [norm_nonneg v.1,norm_nonneg v.2]
  · rw [max_eq_left h]
    constructor <;> nlinarith [norm_nonneg v.1,norm_nonneg v.2]

theorem horizon_monodromy_operator_of_energy (P : RadialState →L[ℂ] RadialState) (A : ℝ)
    (hE : ∀ v, horizonLowerEnergy (P v).1 (P v).2 ≤ horizonLowerEnergy v.1 v.2*Real.exp A) :
    ‖P‖ ≤ sqrt 2*Real.exp (A/2) := by
  let C := sqrt 2*Real.exp (A/2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCsq : C^2 = 2*Real.exp A := by
    dsimp [C]
    rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),pow_two,←Real.exp_add]
    congr 2
    ring
  apply ContinuousLinearMap.opNorm_le_bound P hC
  intro v
  have hb : ‖P v‖^2 ≤ 2*Real.exp A*‖v‖^2 := by
    calc
      _ ≤ horizonLowerEnergy (P v).1 (P v).2 := (horizon_monodromy_pair_energy _).1
      _ ≤ horizonLowerEnergy v.1 v.2*Real.exp A := hE v
      _ ≤ (2*‖v‖^2)*Real.exp A := mul_le_mul_of_nonneg_right
        (horizon_monodromy_pair_energy v).2 (Real.exp_pos _).le
      _ = _ := by ring
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg v))).mp
  rw [mul_pow,hCsq]
  exact hb

/-- Actual physical spatial-period operator norm, with explicit free
exponential rate and the proved integrated potential cost. -/
theorem horizon_monodromy_physical_operator (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ K : ℝ, 0 < K ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ s : ℂ, s ≠ 0 →
      ‖horizonMonodromyOperator p ell h s‖ ≤
        sqrt 2*Real.exp (2*π*|s.im|+K/(2*‖s‖*h)) := by
  obtain ⟨K,hK,hE⟩ := horizon_monodromy_physical_energy p ell hell
  refine ⟨K,hK,?_⟩
  intro h hh hh1 s hs
  have ht := horizon_monodromy_operator_of_energy _ _ (hE h hh hh1 s hs)
  have he : (4*π*|s.im|+K/(‖s‖*h))/2 = 2*π*|s.im|+K/(2*‖s‖*h) := by
    field_simp
    ring
  simpa only [he] using ht

theorem horizon_monodromy_frequency_collar (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, 1 ≤ ‖s‖ →
      ‖horizonMonodromyOperator p ell (1/‖s‖) s‖ ≤
        sqrt 2*Real.exp (2*π*|s.im|+K/2) := by
  obtain ⟨K,hK,hb⟩ := horizon_monodromy_physical_operator p ell hell
  refine ⟨K,hK,?_⟩
  intro s hs
  have hn : 0 < ‖s‖ := by linarith
  have hh : 0 < 1/‖s‖ := one_div_pos.mpr hn
  have hh1 : 1/‖s‖ ≤ 1 := (div_le_one hn).mpr hs
  have ht := hb (1/‖s‖) hh hh1 s (norm_pos_iff.mp hn)
  have he : K/(2*‖s‖*(1/‖s‖)) = K/2 := by field_simp
  simpa only [he] using ht

end RWZ
