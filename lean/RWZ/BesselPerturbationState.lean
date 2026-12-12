import RWZ.BesselPerturbationSeries

/-! Actual classical state and ODE of the constructed regular ordered sum.
Both weighted error rows follow from the actual endpoint Green action;
no differentiation of a pointwise error or assumed selected solution. -/
namespace RWZ
open Complex Filter Set MeasureTheory
open scoped Topology

theorem bessel_perturbation_solution_forcing (upper : Bool) {q : ℝ → ℂ} {ε : ℝ}
    (hq : BesselPerturbationData q ε) :
    ContinuousOn (fun t => q t * besselPerturbationSolution upper q t) (Ioi 0) ∧
      ∀ t, 0 < t → ‖q t * besselPerturbationSolution upper q t‖ ≤
        (ε * (besselMatchColumnConstant * Real.exp (4 * besselPerturbationRate ε))) *
          (besselMatchWeight false t / (t * Real.sqrt t)) :=
  bessel_perturbation_forcing_control hq
    (mul_nonneg bessel_match_column_constant_bounds.2.2.2 (Real.exp_pos _).le)
    (bessel_perturbation_solution_continuousOn upper hq)
    (fun _ ht => bessel_perturbation_solution_uniform_bound upper hq ht)

theorem bessel_perturbation_solution_hasDerivAt (upper : Bool) {q : ℝ → ℂ} {ε s : ℝ}
    (hq : BesselPerturbationData q ε) (hs : 0 < s) :
    HasDerivAt (besselPerturbationSolution upper q) (besselPerturbationSolutionFirst upper q s) s := by
  have hF := bessel_perturbation_solution_forcing upper hq
  have hY : 0 ≤ ε * (besselMatchColumnConstant * Real.exp (4 * besselPerturbationRate ε)) :=
    mul_nonneg hq.nonneg (mul_nonneg bessel_match_column_constant_bounds.2.2.2 (Real.exp_pos _).le)
  have hP := bessel_match_ray_column_hasDerivAt false upper hs
  have hG := bessel_perturbation_green_hasDerivAt upper hY hF.1 hF.2 hs
  apply (hP.add hG).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
  exact bessel_perturbation_solution_equation upper hq ht

theorem bessel_perturbation_solution_first_hasDerivAt (upper : Bool) {q : ℝ → ℂ} {ε s : ℝ}
    (hq : BesselPerturbationData q ε) (hs : 0 < s) :
    HasDerivAt (besselPerturbationSolutionFirst upper q)
      ((besselMatchComparisonCoefficient s + q s) * besselPerturbationSolution upper q s) s := by
  have hF := bessel_perturbation_solution_forcing upper hq
  have hY : 0 ≤ ε * (besselMatchColumnConstant * Real.exp (4 * besselPerturbationRate ε)) :=
    mul_nonneg hq.nonneg (mul_nonneg bessel_match_column_constant_bounds.2.2.2 (Real.exp_pos _).le)
  have hP := bessel_match_ray_first_hasDerivAt false upper hs
  have hG := bessel_perturbation_green_first_hasDerivAt upper hY hF.1 hF.2 hs
  apply (hP.add hG).congr_deriv
  rw [bessel_perturbation_solution_equation upper hq hs]
  ring

/-- Actual second derivative existence, not only a totalized deriv identity. -/
theorem bessel_perturbation_solution_deriv_hasDerivAt (upper : Bool) {q : ℝ → ℂ} {ε s : ℝ}
    (hq : BesselPerturbationData q ε) (hs : 0 < s) :
    HasDerivAt (deriv (besselPerturbationSolution upper q))
      ((besselMatchComparisonCoefficient s + q s) * besselPerturbationSolution upper q s) s := by
  have heq : deriv (besselPerturbationSolution upper q) =ᶠ[𝓝 s] besselPerturbationSolutionFirst upper q := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
    exact (bessel_perturbation_solution_hasDerivAt upper hq ht).deriv
  exact (bessel_perturbation_solution_first_hasDerivAt upper hq hs).congr_of_eventuallyEq heq

/-- The constructed sum is an actual solution of the singular perturbed ODE. -/
theorem bessel_perturbation_solution_ode (upper : Bool) {q : ℝ → ℂ} {ε s : ℝ}
    (hq : BesselPerturbationData q ε) (hs : 0 < s) :
    deriv (deriv (besselPerturbationSolution upper q)) s =
      (besselMatchComparisonCoefficient s + q s) * besselPerturbationSolution upper q s := by
  have heq : deriv (besselPerturbationSolution upper q) =ᶠ[𝓝 s] besselPerturbationSolutionFirst upper q := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
    exact (bessel_perturbation_solution_hasDerivAt upper hq ht).deriv
  exact heq.deriv_eq.trans (bessel_perturbation_solution_first_hasDerivAt upper hq hs).deriv

noncomputable def besselPerturbationSolutionRow (first upper : Bool) (q : ℝ → ℂ) (s : ℝ) : ℂ :=
  if first then deriv (besselPerturbationSolution upper q) s else besselPerturbationSolution upper q s

/-- Both actual state errors retain vanishing endpoint mass H(s). -/
theorem bessel_perturbation_solution_row_mass_error (first upper : Bool) {q : ℝ → ℂ} {ε s : ℝ}
    (hq : BesselPerturbationData q ε) (hs : 0 < s) :
    ‖besselPerturbationSolutionRow first upper q s - besselPerturbationTermRow first upper q 0 s‖ ≤
      (ε * besselMatchColumnConstant ^ 3 * Real.exp (4 * besselPerturbationRate ε)) *
        besselPerturbationMass s * besselMatchWeight first s := by
  have hY : 0 ≤ besselMatchColumnConstant * Real.exp (4 * besselPerturbationRate ε) :=
    mul_nonneg bessel_match_column_constant_bounds.2.2.2 (Real.exp_pos _).le
  have h := bessel_perturbation_operator_mass_bound first upper hq hY
    (bessel_perturbation_solution_continuousOn upper hq)
    (fun _ ht => bessel_perturbation_solution_uniform_bound upper hq ht) hs
  have heq : besselPerturbationSolutionRow first upper q s - besselPerturbationTermRow first upper q 0 s =
      besselPerturbationGreenRow first upper (fun t => q t * besselPerturbationSolution upper q t) s := by
    cases first
    · simp only [besselPerturbationSolutionRow, besselPerturbationTermRow, Bool.false_eq_true, if_false]
      rw [bessel_perturbation_solution_equation upper hq hs, add_sub_cancel_left]
    · simp only [besselPerturbationSolutionRow, besselPerturbationTermRow, if_true,
        (bessel_perturbation_solution_hasDerivAt upper hq hs).deriv, besselPerturbationSolutionFirst,
        add_sub_cancel_left]
  rw [heq]
  convert h using 1
  ring

/-- Explicit epsilon*exp(const*epsilon) error, with BOTH proved weighted rows. -/
theorem bessel_perturbation_solution_two_row_error (first upper : Bool) {q : ℝ → ℂ} {ε s : ℝ}
    (hq : BesselPerturbationData q ε) (hs : 0 < s) :
    ‖besselPerturbationSolutionRow first upper q s - besselPerturbationTermRow first upper q 0 s‖ ≤
      (4 * besselMatchColumnConstant ^ 3 * ε * Real.exp (4 * besselMatchColumnConstant ^ 2 * ε)) *
        besselMatchWeight first s := by
  have h := bessel_perturbation_solution_row_mass_error first upper hq hs
  have hD := bessel_match_column_constant_bounds.2.2.2
  have hε := hq.nonneg
  have hp : 0 ≤ ε * besselMatchColumnConstant ^ 3 * Real.exp (4 * besselPerturbationRate ε) := by
    positivity
  have hh := mul_le_mul_of_nonneg_left (bessel_perturbation_mass_bounds s).2 hp
  have hhh := mul_le_mul_of_nonneg_right hh (bessel_match_weight_pos first hs).le
  apply h.trans
  convert hhh using 1
  dsimp [besselPerturbationRate]
  congr 1
  ring

end RWZ
