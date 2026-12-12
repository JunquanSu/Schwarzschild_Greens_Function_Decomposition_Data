import RWZ.BesselPerturbationFactorial
import RWZ.BesselPerturbationOperator

/-! Actual regular perturbed column as the sum of its ordered Bessel
iterates. The Volterra equation follows by absolute integral/sum exchange,
not by postulating a fixed point or selected physical solution. -/
namespace RWZ
open Complex Filter Set MeasureTheory
open scoped Topology

noncomputable def besselPerturbationSolution (upper : Bool) (q : ℝ → ℂ) (s : ℝ) : ℂ :=
  ∑' n : ℕ, besselPerturbationTerm upper q n s

noncomputable def besselPerturbationSolutionFirst (upper : Bool) (q : ℝ → ℂ) (s : ℝ) : ℂ :=
  besselMatchRayFirst false upper s +
    besselPerturbationGreenRow true upper (fun t => q t * besselPerturbationSolution upper q t) s

theorem bessel_perturbation_exp_hasSum (a : ℝ) :
    HasSum (fun n : ℕ => a ^ n / (n.factorial : ℝ)) (Real.exp a) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp ℝ a

theorem bessel_perturbation_rows_summable (first upper : Bool) {q : ℝ → ℂ} {ε s : ℝ}
    (hq : BesselPerturbationData q ε) (hs : 0 < s) :
    Summable (fun n => besselPerturbationTermRow first upper q n s) :=
  Summable.of_norm_bounded _ ((Real.summable_pow_div_factorial (4 * besselPerturbationRate ε)).mul_left
    besselMatchColumnConstant) (fun n => bessel_perturbation_term_uniform_bound first upper hq n hs)

theorem bessel_perturbation_solution_continuousOn (upper : Bool) {q : ℝ → ℂ} {ε : ℝ}
    (hq : BesselPerturbationData q ε) : ContinuousOn (besselPerturbationSolution upper q) (Ioi 0) := by
  apply continuousOn_tsum (fun n => (bessel_perturbation_term_coarse_control upper hq n).1)
    ((Real.summable_pow_div_factorial (4 * besselPerturbationRate ε)).mul_left besselMatchColumnConstant)
  intro n s hs
  simpa only [bessel_perturbation_term_zero_row] using bessel_perturbation_term_uniform_bound false upper hq n hs

/-- Summation of the proved ordered factorial bounds retains the endpoint mass. -/
theorem bessel_perturbation_solution_mass_bound (upper : Bool) {q : ℝ → ℂ} {ε s : ℝ}
    (hq : BesselPerturbationData q ε) (hs : 0 < s) :
    ‖besselPerturbationSolution upper q s‖ ≤
      (besselMatchColumnConstant * Real.exp (besselPerturbationRate ε * besselPerturbationMass s)) *
        besselMatchWeight false s := by
  have hsum := (bessel_perturbation_exp_hasSum (besselPerturbationRate ε * besselPerturbationMass s)).mul_left
    (besselMatchColumnConstant * besselMatchWeight false s)
  have hb (n : ℕ) : ‖besselPerturbationTerm upper q n s‖ ≤
      (besselMatchColumnConstant * besselMatchWeight false s) *
        ((besselPerturbationRate ε * besselPerturbationMass s) ^ n / (n.factorial : ℝ)) := by
    have h := bessel_perturbation_term_factorial_bound upper hq n false s hs
    rw [bessel_perturbation_term_zero_row] at h
    calc
      _ ≤ (besselMatchColumnConstant * besselPerturbationRate ε ^ n * besselPerturbationMass s ^ n /
          (n.factorial : ℝ)) * besselMatchWeight false s := h
      _ = _ := by rw [mul_pow]; ring
  have h := tsum_of_norm_bounded hsum hb
  unfold besselPerturbationSolution
  convert h using 1
  ring

theorem bessel_perturbation_solution_uniform_bound (upper : Bool) {q : ℝ → ℂ} {ε s : ℝ}
    (hq : BesselPerturbationData q ε) (hs : 0 < s) :
    ‖besselPerturbationSolution upper q s‖ ≤
      (besselMatchColumnConstant * Real.exp (4 * besselPerturbationRate ε)) * besselMatchWeight false s := by
  apply (bessel_perturbation_solution_mass_bound upper hq hs).trans
  have hR : 0 ≤ besselPerturbationRate ε := mul_nonneg hq.nonneg (sq_nonneg _)
  have he := Real.exp_le_exp.mpr (show besselPerturbationRate ε * besselPerturbationMass s ≤
      4 * besselPerturbationRate ε by nlinarith only [mul_le_mul_of_nonneg_left (bessel_perturbation_mass_bounds s).2 hR])
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he bessel_match_column_constant_bounds.2.2.2)
    (bessel_match_weight_pos false hs).le

/-- The actual regular solution satisfies its actual origin Volterra equation. -/
theorem bessel_perturbation_solution_equation (upper : Bool) {q : ℝ → ℂ} {ε s : ℝ}
    (hq : BesselPerturbationData q ε) (hs : 0 < s) :
    besselPerturbationSolution upper q s = besselMatchRayColumn false upper s +
      besselPerturbationGreenRow false upper (fun t => q t * besselPerturbationSolution upper q t) s := by
  let F : ℕ → ℝ → ℂ := fun n t => besselMatchPathRow false upper s t * (q t * besselPerturbationTerm upper q n t)
  have hi (n : ℕ) : Integrable (F n) (volume.restrict (Ioc 0 s)) :=
    bessel_perturbation_term_integrable false upper hq n hs
  let B := ε * besselMatchColumnConstant ^ 3 * besselMatchWeight false s * besselPerturbationMass s
  have hb (n : ℕ) : (∫ t : ℝ in Ioc 0 s, ‖F n t‖) ≤
      B * ((4 * besselPerturbationRate ε) ^ n / (n.factorial : ℝ)) := by
    let Y := besselMatchColumnConstant * ((4 * besselPerturbationRate ε) ^ n / (n.factorial : ℝ))
    have hY : 0 ≤ Y := by
      have hD := bessel_match_column_constant_bounds.2.2.2
      have hR : 0 ≤ besselPerturbationRate ε := mul_nonneg hq.nonneg (sq_nonneg _)
      dsimp [Y]
      positivity
    have h := (bessel_perturbation_operator_integrable_norm false upper hq hY
      (bessel_perturbation_term_coarse_control upper hq n).1
      (fun t ht => by simpa only [bessel_perturbation_term_zero_row] using
        bessel_perturbation_term_weighted_uniform_bound false upper hq n ht) hs).2
    convert h using 1
    dsimp [B, Y]
    ring
  have hsum : Summable (fun n => ∫ t : ℝ in Ioc 0 s, ‖F n t‖) :=
    Summable.of_nonneg_of_le (fun n => MeasureTheory.integral_nonneg (fun t => norm_nonneg _)) hb
      ((Real.summable_pow_div_factorial (4 * besselPerturbationRate ε)).mul_left B)
  have hswap := integral_tsum_of_summable_integral_norm hi hsum
  have hseries : Summable (fun n => besselPerturbationTerm upper q n s) := by
    simpa only [bessel_perturbation_term_zero_row] using bessel_perturbation_rows_summable false upper hq hs
  unfold besselPerturbationSolution
  rw [hseries.tsum_eq_zero_add]
  change besselMatchRayColumn false upper s + (∑' n, ∫ t : ℝ in Ioc 0 s, F n t) = _
  rw [hswap]
  simp only [F, tsum_mul_left, besselPerturbationGreenRow]

end RWZ
