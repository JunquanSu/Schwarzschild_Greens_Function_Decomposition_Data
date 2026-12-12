import RWZ.BesselPerturbationWindow

/-! Production facade: constructive finite-window regular column, actual ODE,
original regular endpoint units and both weighted error rows. This is an
actual Bessel regular solution, not a selected full physical RW solution. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

/-- Full regular-column existence under finite-window coefficient data. -/
theorem bessel_perturbation_regular_exists (upper : Bool) {R ε : ℝ} {q : ℝ → ℂ}
    (hR : 0 < R) (hε : 0 ≤ ε) (hqc : ContinuousOn q (Ioc 0 R))
    (hqb : ∀ t ∈ Ioc 0 R, ‖q t‖ ≤ ε / (t * Real.sqrt t)) :
    ∃ y : ℝ → ℂ,
      (∀ s ∈ Ioc 0 R, HasDerivAt y (deriv y s) s ∧
        HasDerivAt (deriv y) ((besselMatchComparisonCoefficient s + q s) * y s) s) ∧
      (∀ first : Bool, Tendsto (fun s : ℝ => (if first then deriv y s else y s) /
        (besselPerturbationLeading upper * (besselPerturbationOriginWeight first s : ℂ))) (𝓝[>] 0)
          (𝓝 (if first then (3 / 2 : ℂ) else 1))) ∧
      (∀ (first : Bool) s, s ∈ Ioc 0 R →
        ‖(if first then deriv y s else y s) - besselPerturbationTermRow first upper q 0 s‖ ≤
          (4 * besselMatchColumnConstant ^ 3 * ε * Real.exp (4 * besselMatchColumnConstant ^ 2 * ε)) *
            besselMatchWeight first s) := by
  refine ⟨besselPerturbationWindowSolution upper R q, ?_, ?_, ?_⟩
  · intro s hs
    have hd := bessel_perturbation_window_data hR hε hqc hqb
    have hFirst := bessel_perturbation_solution_hasDerivAt upper hd hs.1
    have hSecond := bessel_perturbation_solution_deriv_hasDerivAt upper hd hs.1
    rw [bessel_perturbation_window_extension_eq R q hs.2] at hSecond
    exact ⟨hFirst.differentiableAt.hasDerivAt, hSecond⟩
  · intro first
    exact bessel_perturbation_window_origin_units first upper hR hε hqc hqb
  · intro first s hs
    exact bessel_perturbation_window_two_row_error first upper hR hε hqc hqb hs

/-- The constructed positive-ray function is nontrivial for all admissible data. -/
theorem bessel_perturbation_solution_not_identically_zero (upper : Bool) {q : ℝ → ℂ} {ε : ℝ}
    (hq : BesselPerturbationData q ε) : besselPerturbationSolution upper q ≠ (fun _ => 0) := by
  intro heq
  have hunit := bessel_perturbation_solution_origin_units false upper hq
  have hzero : Tendsto (fun s : ℝ => besselPerturbationSolutionRow false upper q s /
      (besselPerturbationLeading upper * (besselPerturbationOriginWeight false s : ℂ))) (𝓝[>] 0) (𝓝 0) := by
    simp only [besselPerturbationSolutionRow, Bool.false_eq_true, if_false, heq, zero_div]
    exact tendsto_const_nhds
  have h := tendsto_nhds_unique hunit hzero
  norm_num at h

end RWZ
