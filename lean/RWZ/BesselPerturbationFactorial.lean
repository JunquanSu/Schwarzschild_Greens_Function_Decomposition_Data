import RWZ.BesselPerturbationIterates

/-! Actual ordered-integral factorial estimates for both Bessel state rows.
The exact cumulative h moment supplies the denominator n!, not a hypothesis. -/
namespace RWZ
open Complex Filter Set MeasureTheory
open scoped Topology

noncomputable def besselPerturbationRate (ε : ℝ) : ℝ := ε * besselMatchColumnConstant ^ 2

theorem bessel_perturbation_term_integrable (first upper : Bool) {q : ℝ → ℂ} {ε s : ℝ}
    (hq : BesselPerturbationData q ε) (n : ℕ) (hs : 0 < s) :
    IntegrableOn (fun t => besselMatchPathRow first upper s t * (q t * besselPerturbationTerm upper q n t))
      (Ioc 0 s) := by
  let Y := besselMatchColumnConstant * (4 * ε * besselMatchColumnConstant ^ 2) ^ n
  have hY : 0 ≤ Y := by
    dsimp [Y]
    exact mul_nonneg bessel_match_column_constant_bounds.2.2.2
      (pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) hq.nonneg) (sq_nonneg _)) n)
  have hc := bessel_perturbation_term_coarse_control upper hq n
  have hint := (bessel_match_actual_action_integrable_bound first upper hs hq.nonneg hY q
    (besselPerturbationTerm upper q n)
    ((hq.continuous.mono (fun _ ht => ht.1)).aestronglyMeasurable measurableSet_Ioc)
    ((hc.1.mono (fun _ ht => ht.1)).aestronglyMeasurable measurableSet_Ioc)
    (fun t ht => hq.bound t ht.1) (fun t ht => by
      simpa only [bessel_perturbation_term_zero_row] using hc.2 false t ht.1)).1
  apply hint.congr_fun _ measurableSet_Ioc
  intro t _
  ring

/-- The next actual integrand has the exact ordered moment majorant. -/
theorem bessel_perturbation_step_factorial (first upper : Bool) {q : ℝ → ℂ} {ε s : ℝ}
    (hq : BesselPerturbationData q ε) (n : ℕ)
    (ih : ∀ t, 0 < t → ‖besselPerturbationTerm upper q n t‖ ≤
      (besselMatchColumnConstant * besselPerturbationRate ε ^ n * besselPerturbationMass t ^ n /
        (n.factorial : ℝ)) * besselMatchWeight false t) (hs : 0 < s) :
    (∫ t : ℝ in Ioc 0 s,
      ‖besselMatchPathRow first upper s t * (q t * besselPerturbationTerm upper q n t)‖) ≤
      (besselMatchColumnConstant * besselPerturbationRate ε ^ (n + 1) * besselPerturbationMass s ^ (n + 1) /
        ((n + 1).factorial : ℝ)) * besselMatchWeight first s := by
  let K := (besselMatchColumnConstant * besselPerturbationRate ε ^ (n + 1) / (n.factorial : ℝ)) *
    besselMatchWeight first s
  have hint := bessel_perturbation_term_integrable first upper hq n hs
  have hdom : IntegrableOn (fun t => K * (besselMatchMajorant t * besselPerturbationMass t ^ n)) (Ioc 0 s) :=
    ((bessel_perturbation_mass_moment_integrable n).mono_set (fun _ ht => ht.1)).const_mul K
  have hpoint (t : ℝ) (ht : t ∈ Ioc 0 s) :
      ‖besselMatchPathRow first upper s t * (q t * besselPerturbationTerm upper q n t)‖ ≤
        K * (besselMatchMajorant t * besselPerturbationMass t ^ n) := by
    let Y := besselMatchColumnConstant * besselPerturbationRate ε ^ n * besselPerturbationMass t ^ n /
      (n.factorial : ℝ)
    have hY : 0 ≤ Y := by
      dsimp [Y, besselPerturbationRate]
      exact div_nonneg (mul_nonneg (mul_nonneg bessel_match_column_constant_bounds.2.2.2
        (pow_nonneg (mul_nonneg hq.nonneg (sq_nonneg _)) n))
          (pow_nonneg (bessel_perturbation_mass_bounds t).1 n)) (Nat.cast_nonneg _)
    have h := bessel_match_actual_perturbation_integrand first upper ht.1 ht.2 hq.nonneg hY
      (hq.bound t ht.1) (ih t ht.1)
    rw [norm_mul, bessel_match_path_row_norm]
    rw [norm_mul, norm_mul] at h
    rw [norm_mul]
    convert h using 1 <;> dsimp [K, Y, besselPerturbationRate] <;>
      (try simp only [pow_succ]) <;> ring
  calc
    _ ≤ ∫ t : ℝ in Ioc 0 s, K * (besselMatchMajorant t * besselPerturbationMass t ^ n) := by
      apply integral_mono_ae hint.norm hdom
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hpoint t ht
    _ = K * (besselPerturbationMass s ^ (n + 1) / (n + 1 : ℕ)) := by
      rw [MeasureTheory.integral_const_mul, bessel_perturbation_mass_moment n hs.le]
    _ = _ := by
      dsimp [K]
      rw [Nat.factorial_succ, Nat.cast_mul]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- All actual ordered terms and actual derivative rows have factorial bounds. -/
theorem bessel_perturbation_term_factorial_bound (upper : Bool) {q : ℝ → ℂ} {ε : ℝ}
    (hq : BesselPerturbationData q ε) : ∀ n : ℕ, ∀ first s, 0 < s →
    ‖besselPerturbationTermRow first upper q n s‖ ≤
      (besselMatchColumnConstant * besselPerturbationRate ε ^ n * besselPerturbationMass s ^ n /
        (n.factorial : ℝ)) * besselMatchWeight first s := by
  intro n
  induction n with
  | zero =>
    intro first s hs
    simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] using
      bessel_perturbation_seed_row_bound first upper hs
  | succ n ih =>
    intro first s hs
    have h := bessel_perturbation_step_factorial first upper hq n
      (fun t ht => by simpa only [bessel_perturbation_term_zero_row] using ih false t ht) hs
    change ‖∫ t : ℝ in Ioc 0 s,
      besselMatchPathRow first upper s t * (q t * besselPerturbationTerm upper q n t)‖ ≤ _
    exact (norm_integral_le_integral_norm _).trans h

theorem bessel_perturbation_weight_le_one (first : Bool) {s : ℝ} (_hs : 0 < s) :
    besselMatchWeight first s ≤ 1 := by
  by_cases hs1 : s ≤ 1
  · have hsq : Real.sqrt s ≤ 1 := Real.sqrt_le_one.mpr hs1
    cases first <;> simp only [besselMatchWeight, if_pos hs1, Bool.false_eq_true, if_false, if_true]
    · exact mul_le_one₀ hs1 (Real.sqrt_nonneg _) hsq
    · exact hsq
  · simp [besselMatchWeight, hs1]

/-- The actual weighted majorant is uniform over the positive observation ray. -/
theorem bessel_perturbation_term_weighted_uniform_bound (first upper : Bool) {q : ℝ → ℂ} {ε s : ℝ}
    (hq : BesselPerturbationData q ε) (n : ℕ) (hs : 0 < s) :
    ‖besselPerturbationTermRow first upper q n s‖ ≤
      (besselMatchColumnConstant * ((4 * besselPerturbationRate ε) ^ n / (n.factorial : ℝ))) *
        besselMatchWeight first s := by
  have h := bessel_perturbation_term_factorial_bound upper hq n first s hs
  have hR : 0 ≤ besselPerturbationRate ε := mul_nonneg hq.nonneg (sq_nonneg _)
  have hM := pow_le_pow_left₀ (bessel_perturbation_mass_bounds s).1 (bessel_perturbation_mass_bounds s).2 n
  have hh := mul_le_mul_of_nonneg_left hM (mul_nonneg bessel_match_column_constant_bounds.2.2.2 (pow_nonneg hR n))
  have hd := div_le_div_of_nonneg_right hh (Nat.cast_nonneg n.factorial)
  calc
    _ ≤ (besselMatchColumnConstant * besselPerturbationRate ε ^ n * 4 ^ n / (n.factorial : ℝ)) *
        besselMatchWeight first s := h.trans (mul_le_mul_of_nonneg_right hd (bessel_match_weight_pos first hs).le)
    _ = _ := by rw [mul_pow]; ring

/-- A genuine summable uniform majorant, independent of the observation point. -/
theorem bessel_perturbation_term_uniform_bound (first upper : Bool) {q : ℝ → ℂ} {ε s : ℝ}
    (hq : BesselPerturbationData q ε) (n : ℕ) (hs : 0 < s) :
    ‖besselPerturbationTermRow first upper q n s‖ ≤
      besselMatchColumnConstant * ((4 * besselPerturbationRate ε) ^ n / (n.factorial : ℝ)) := by
  have h := bessel_perturbation_term_weighted_uniform_bound first upper hq n hs
  have hR : 0 ≤ besselPerturbationRate ε := mul_nonneg hq.nonneg (sq_nonneg _)
  exact h.trans (mul_le_of_le_one_right
    (mul_nonneg bessel_match_column_constant_bounds.2.2.2 (div_nonneg (pow_nonneg (by positivity) n) (Nat.cast_nonneg _)))
    (bessel_perturbation_weight_le_one first hs))

end RWZ
