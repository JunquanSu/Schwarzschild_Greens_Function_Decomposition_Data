import RWZ.BesselPerturbationRegular

/-! Exact actual-constructor controls. The saved Mathematica companion uses
an actual constant-perturbation BesselI family as a separate algebra route;
it is not a premise of these Lean proofs or physical matching. -/
namespace RWZ
open Complex Filter Set MeasureTheory
open scoped Topology Real

theorem bessel_perturbation_control_zero_data :
    BesselPerturbationData (fun _ => 0) 0 := by
  refine ⟨le_rfl, continuousOn_const, ?_⟩
  intro t _
  simp

theorem bessel_perturbation_control_zero_higher_terms (first upper : Bool) (n : ℕ) (s : ℝ) :
    besselPerturbationTermRow first upper (fun _ => 0) (n + 1) s = 0 := by
  simp [besselPerturbationTermRow, besselPerturbationGreenRow]

/-- Actual zero perturbation recovers the actual frozen regular Bessel basis. -/
theorem bessel_perturbation_control_zero_solution (upper : Bool) {s : ℝ} (hs : 0 < s) :
    besselPerturbationSolution upper (fun _ => 0) s = besselMatchRayColumn false upper s := by
  have h := bessel_perturbation_solution_equation upper bessel_perturbation_control_zero_data hs
  simpa [besselPerturbationGreenRow] using h

theorem bessel_perturbation_control_zero_derivative (upper : Bool) {s : ℝ} (hs : 0 < s) :
    deriv (besselPerturbationSolution upper (fun _ => 0)) s = besselMatchRayFirst false upper s := by
  rw [(bessel_perturbation_solution_hasDerivAt upper bessel_perturbation_control_zero_data hs).deriv]
  simp [besselPerturbationSolutionFirst, besselPerturbationGreenRow]

theorem bessel_perturbation_control_mass_one : besselPerturbationMass 1 = 2 := by
  rw [bessel_perturbation_mass_eq_integral (by norm_num : (0 : ℝ) ≤ 1)]
  exact bessel_match_majorant_small_integral

/-- Omitting the actual ordered moment denominator fails exactly at n=1,s=1. -/
theorem bessel_perturbation_control_rejects_factorial_omission :
    (∫ t : ℝ in Ioc 0 1, besselMatchMajorant t * besselPerturbationMass t) ≠ besselPerturbationMass 1 ^ 2 := by
  have h := bessel_perturbation_mass_moment 1 (by norm_num : (0 : ℝ) ≤ 1)
  norm_num only [pow_one, Nat.reduceAdd, Nat.cast_ofNat, bessel_perturbation_control_mass_one] at h
  rw [h, bessel_perturbation_control_mass_one]
  norm_num

/-- Wrong regular unit -1 is rejected for the actual constructed value. -/
theorem bessel_perturbation_control_rejects_unit_sign (upper : Bool) {q : ℝ → ℂ} {ε : ℝ}
    (hq : BesselPerturbationData q ε) :
    ¬ Tendsto (fun s : ℝ => besselPerturbationSolution upper q s /
      (besselPerturbationLeading upper * ((s * Real.sqrt s : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 (-1)) := by
  intro h
  have hu := bessel_perturbation_solution_origin_units false upper hq
  have heq := tendsto_nhds_unique hu h
  norm_num at heq

/-- Explicit nonzero coefficient input on0<t<=1. -/
theorem bessel_perturbation_control_constant_quarter_bound :
    ∀ t ∈ Ioc (0 : ℝ) 1, ‖(1 / 4 : ℂ)‖ ≤ (1 / 4 : ℝ) / (t * Real.sqrt t) := by
  intro t ht
  have hw : t * Real.sqrt t ≤ 1 := by
    simpa [besselMatchWeight, ht.2] using bessel_perturbation_weight_le_one false ht.1
  have hp : 0 < t * Real.sqrt t := mul_pos ht.1 (Real.sqrt_pos.2 ht.1)
  norm_num only [norm_div, norm_one, norm_ofNat]
  apply (le_div_iff₀ hp).2
  nlinarith only [hw]

/-- This is an actual nonzero-q construction: the comparison+quarter
coefficient vanishes at1, hence the constructed second derivative is0. -/
theorem bessel_perturbation_control_nonzero_constant_ode (upper : Bool) :
    deriv (deriv (besselPerturbationWindowSolution upper 1 (fun _ => (1 / 4 : ℂ)))) 1 = 0 := by
  have h := bessel_perturbation_window_ode upper (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) continuousOn_const bessel_perturbation_control_constant_quarter_bound
    (show (1 : ℝ) ∈ Ioc 0 1 by constructor <;> norm_num)
  norm_num [besselMatchComparisonCoefficient] at h
  exact h

/-- A singular t^-1/2 column cannot be smuggled into this regular weighted space. -/
theorem bessel_perturbation_control_rejects_singular_regular_bound :
    ¬ ∃ Y : ℝ, 0 ≤ Y ∧ ∀ t ∈ Ioc (0 : ℝ) 1, 1 / Real.sqrt t ≤ Y * (t * Real.sqrt t) := by
  rintro ⟨Y, hY, hbound⟩
  let t := 1 / (2 * (Y + 1))
  have hden : 0 < 2 * (Y + 1) := by positivity
  have ht : 0 < t := one_div_pos.mpr hden
  have heq : 2 * (Y + 1) * t = 1 := by dsimp [t]; field_simp
  have ht1 : t ≤ 1 := by nlinarith only [heq, hY, ht]
  have hYt : Y * t ≤ 1 / 2 := by nlinarith only [heq, ht]
  have hh := hbound t ⟨ht, ht1⟩
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hmul := mul_le_mul_of_nonneg_right hh hs.le
  have hprod : (Y * (t * Real.sqrt t)) * Real.sqrt t = Y * t ^ 2 := by
    calc
      _ = Y * t * (Real.sqrt t ^ 2) := by ring
      _ = _ := by rw [Real.sq_sqrt ht.le]; ring
  rw [div_mul_cancel₀ _ hs.ne', hprod] at hmul
  have hcap := mul_le_mul_of_nonneg_right hYt ht.le
  nlinarith only [hmul, hcap, ht1]

#print axioms bessel_perturbation_regular_exists
#print axioms bessel_perturbation_solution_equation
#print axioms bessel_perturbation_solution_ode
#print axioms bessel_perturbation_solution_two_row_error
#print axioms bessel_perturbation_solution_origin_units
#print axioms bessel_perturbation_window_ode
#print axioms bessel_perturbation_window_origin_units
#print axioms bessel_perturbation_control_zero_solution
#print axioms bessel_perturbation_control_nonzero_constant_ode
#print axioms bessel_perturbation_control_rejects_factorial_omission
#print axioms bessel_perturbation_control_rejects_unit_sign
#print axioms bessel_perturbation_control_rejects_singular_regular_bound

end RWZ
