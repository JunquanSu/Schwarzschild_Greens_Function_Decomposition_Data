import RWZ.BesselPerturbationEndpoint

/-! Actual ordered iterates, always using the frozen actual Bessel kernel.
Coefficient data is an explicit input; no selected perturbed solution or
iterate/kernel bound is supplied by a caller. -/
namespace RWZ
open Complex Filter Set MeasureTheory
open scoped Topology

structure BesselPerturbationData (q : ℝ → ℂ) (ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  continuous : ContinuousOn q (Ioi 0)
  bound : ∀ t, 0 < t → ‖q t‖ ≤ ε / (t * Real.sqrt t)

noncomputable def besselPerturbationTerm (upper : Bool) (q : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => besselMatchRayColumn false upper
  | n + 1 => besselPerturbationGreenRow false upper (fun t => q t * besselPerturbationTerm upper q n t)

noncomputable def besselPerturbationTermRow (first upper : Bool) (q : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => if first then besselMatchRayFirst false upper else besselMatchRayColumn false upper
  | n + 1 => besselPerturbationGreenRow first upper (fun t => q t * besselPerturbationTerm upper q n t)

theorem bessel_perturbation_term_zero_row (upper : Bool) (q : ℝ → ℂ) (n : ℕ) :
    besselPerturbationTermRow false upper q n = besselPerturbationTerm upper q n := by
  cases n <;> rfl

theorem bessel_perturbation_forcing_control {q : ℝ → ℂ} {ε Y : ℝ} (hq : BesselPerturbationData q ε)
    (_hY : 0 ≤ Y) {f : ℝ → ℂ} (hfc : ContinuousOn f (Ioi 0))
    (hf : ∀ t, 0 < t → ‖f t‖ ≤ Y * besselMatchWeight false t) :
    ContinuousOn (fun t => q t * f t) (Ioi 0) ∧
      ∀ t, 0 < t → ‖q t * f t‖ ≤ (ε * Y) * (besselMatchWeight false t / (t * Real.sqrt t)) := by
  refine ⟨hq.continuous.mul hfc, ?_⟩
  intro t ht
  rw [norm_mul]
  have hh := mul_le_mul (hq.bound t ht) (hf t ht) (norm_nonneg _) (div_nonneg hq.nonneg (by positivity))
  convert hh using 1
  ring

theorem bessel_perturbation_green_eq_match_action (first upper : Bool) (q f : ℝ → ℂ) (s : ℝ) :
    besselPerturbationGreenRow first upper (fun t => q t * f t) s = besselMatchActionRow first upper q f s := by
  unfold besselPerturbationGreenRow besselMatchActionRow
  congr 1
  funext t
  ring

theorem bessel_perturbation_operator_coarse_bound (first upper : Bool) {q f : ℝ → ℂ} {ε Y s : ℝ}
    (hq : BesselPerturbationData q ε) (hY : 0 ≤ Y) (hfc : ContinuousOn f (Ioi 0))
    (hf : ∀ t, 0 < t → ‖f t‖ ≤ Y * besselMatchWeight false t) (hs : 0 < s) :
    ‖besselPerturbationGreenRow first upper (fun t => q t * f t) s‖ ≤
      4 * ε * Y * besselMatchColumnConstant ^ 2 * besselMatchWeight first s := by
  rw [bessel_perturbation_green_eq_match_action]
  exact (bessel_match_actual_action_integrable_bound first upper hs hq.nonneg hY q f
    ((hq.continuous.mono (fun _ ht => ht.1)).aestronglyMeasurable measurableSet_Ioc)
    ((hfc.mono (fun _ ht => ht.1)).aestronglyMeasurable measurableSet_Ioc)
    (fun t ht => hq.bound t ht.1) (fun t ht => hf t ht.1)).2

theorem bessel_perturbation_seed_row_bound (first upper : Bool) {s : ℝ} (hs : 0 < s) :
    ‖besselPerturbationTermRow first upper (fun _ => 0) 0 s‖ ≤
      besselMatchColumnConstant * besselMatchWeight first s := by
  have h := bessel_match_actual_ray_columns upper hs
  cases first
  · exact h.1
  · simpa only [besselPerturbationTermRow, if_true, besselMatchRayFirst, norm_mul,
      bessel_bounds_direction_norm, mul_one] using h.2.1

/-- Basic actual continuity and geometric control are established first so
all later ordered integrals are known to exist before using factorial bounds. -/
theorem bessel_perturbation_term_coarse_control (upper : Bool) {q : ℝ → ℂ} {ε : ℝ}
    (hq : BesselPerturbationData q ε) : ∀ n : ℕ,
    ContinuousOn (besselPerturbationTerm upper q n) (Ioi 0) ∧
      ∀ first s, 0 < s → ‖besselPerturbationTermRow first upper q n s‖ ≤
        (besselMatchColumnConstant * (4 * ε * besselMatchColumnConstant ^ 2) ^ n) * besselMatchWeight first s := by
  intro n
  induction n with
  | zero =>
    refine ⟨bessel_match_ray_column_continuousOn false upper, ?_⟩
    intro first s hs
    simpa only [pow_zero, mul_one] using bessel_perturbation_seed_row_bound first upper hs
  | succ n ih =>
    let Y := besselMatchColumnConstant * (4 * ε * besselMatchColumnConstant ^ 2) ^ n
    have hY : 0 ≤ Y := by
      dsimp [Y]
      exact mul_nonneg bessel_match_column_constant_bounds.2.2.2
        (pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) hq.nonneg) (sq_nonneg _)) n)
    have hb : ∀ t, 0 < t → ‖besselPerturbationTerm upper q n t‖ ≤ Y * besselMatchWeight false t := by
      intro t ht
      rw [← bessel_perturbation_term_zero_row upper q n]
      exact ih.2 false t ht
    have hF := bessel_perturbation_forcing_control hq hY ih.1 hb
    refine ⟨?_, ?_⟩
    · intro s hs
      exact (bessel_perturbation_green_hasDerivAt upper (mul_nonneg hq.nonneg hY) hF.1 hF.2 hs).continuousAt.continuousWithinAt
    · intro first s hs
      have h := bessel_perturbation_operator_coarse_bound first upper hq hY ih.1 hb hs
      change ‖besselPerturbationGreenRow first upper (fun t => q t * besselPerturbationTerm upper q n t) s‖ ≤ _
      convert h using 1
      dsimp [Y]
      rw [pow_succ]
      ring

theorem bessel_perturbation_term_hasDerivAt (upper : Bool) {q : ℝ → ℂ} {ε s : ℝ}
    (hq : BesselPerturbationData q ε) (n : ℕ) (hs : 0 < s) :
    HasDerivAt (besselPerturbationTerm upper q n) (besselPerturbationTermRow true upper q n s) s := by
  cases n with
  | zero => exact bessel_match_ray_column_hasDerivAt false upper hs
  | succ n =>
    let Y := besselMatchColumnConstant * (4 * ε * besselMatchColumnConstant ^ 2) ^ n
    have hY : 0 ≤ Y := by
      dsimp [Y]
      exact mul_nonneg bessel_match_column_constant_bounds.2.2.2
        (pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) hq.nonneg) (sq_nonneg _)) n)
    have hC := bessel_perturbation_term_coarse_control upper hq n
    have hb : ∀ t, 0 < t → ‖besselPerturbationTerm upper q n t‖ ≤ Y * besselMatchWeight false t := by
      intro t ht
      simpa only [bessel_perturbation_term_zero_row] using hC.2 false t ht
    have hF := bessel_perturbation_forcing_control hq hY hC.1 hb
    exact bessel_perturbation_green_hasDerivAt upper (mul_nonneg hq.nonneg hY) hF.1 hF.2 hs

end RWZ
