import RWZ.ExteriorCollarCAS

namespace RWZ.ExteriorCollar
open Set Filter MeasureTheory
open scoped Topology

/-- Causal locality of the actual ordered iterates: completing a physical
tail outside its past halfline cannot change its constructed solution. -/
theorem term_local {W J : ℝ → ℂ} {a : ℝ} (he : ∀ u ≤ a, W u = J u) (z : ℂ) :
    ∀ n x, x ≤ a → ExteriorJost.term W z n x = ExteriorJost.term J z n x := by
  intro n
  induction n with
  | zero => intro x hx; rfl
  | succ n ih =>
    intro x hx
    simp only [ExteriorJost.term]
    apply integral_congr_ae
    filter_upwards [] with u
    by_cases hu : u ≤ a
    · rw [he u hu,ih u hu]
    · have hxu : x ≤ u := hx.trans (not_le.mp hu).le
      rw [complex_horizon_kernel_right z hxu]
      ring

theorem envelope_local {W J : ℝ → ℂ} {a x : ℝ} (he : ∀ u ≤ a, W u = J u)
    (z : ℂ) (hx : x ≤ a) : ExteriorJost.envelope W z x = ExteriorJost.envelope J z x :=
  tsum_congr (fun n => term_local he z n x hx)

theorem flux_local {W J : ℝ → ℂ} {a x : ℝ} (he : ∀ u ≤ a, W u = J u)
    (z : ℂ) (hx : x ≤ a) : ExteriorJost.flux W z x = ExteriorJost.flux J z x := by
  unfold ExteriorJost.flux
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Iic] with u hu
  have hua : u ≤ a := hu.trans hx
  simp only [ExteriorJost.density,he u hua,envelope_local he z hua]

theorem wave_local {W J : ℝ → ℂ} {a x : ℝ} (he : ∀ u ≤ a, W u = J u)
    (z : ℂ) (hx : x ≤ a) : ExteriorJost.wave W z x = ExteriorJost.wave J z x := by
  simp only [ExteriorJost.wave,envelope_local he z hx]

theorem wave_prime_local {W J : ℝ → ℂ} {a x : ℝ} (he : ∀ u ≤ a, W u = J u)
    (z : ℂ) (hx : x ≤ a) : ExteriorJost.wavePrime W z x = ExteriorJost.wavePrime J z x := by
  simp only [ExteriorJost.wavePrime,envelope_local he z hx,flux_local he z hx]

end RWZ.ExteriorCollar
