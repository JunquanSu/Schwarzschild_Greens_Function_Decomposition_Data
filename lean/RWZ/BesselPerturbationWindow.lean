import RWZ.BesselPerturbationOrigin

/-! Finite-window regular construction for a coefficient known only on(0,R].
The extension is an explicit mathematical input device; no physical potential
is replaced or identified. Ordered locality is proved below. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

noncomputable def besselPerturbationWindowExtension (R : ℝ) (q : ℝ → ℂ) (t : ℝ) : ℂ :=
  if t ≤ R then q t else q R * ((R * Real.sqrt R : ℝ) : ℂ) / ((t * Real.sqrt t : ℝ) : ℂ)

theorem bessel_perturbation_window_extension_eq (R : ℝ) (q : ℝ → ℂ) {t : ℝ} (ht : t ≤ R) :
    besselPerturbationWindowExtension R q t = q t := if_pos ht

/-- The finite-window bound is enough to construct full coefficient data. -/
theorem bessel_perturbation_window_data {R ε : ℝ} {q : ℝ → ℂ} (hR : 0 < R) (hε : 0 ≤ ε)
    (hqc : ContinuousOn q (Ioc 0 R))
    (hqb : ∀ t ∈ Ioc 0 R, ‖q t‖ ≤ ε / (t * Real.sqrt t)) :
    BesselPerturbationData (besselPerturbationWindowExtension R q) ε := by
  have hwR : 0 < R * Real.sqrt R := mul_pos hR (Real.sqrt_pos.2 hR)
  have htail : ContinuousOn (fun t : ℝ => q R * ((R * Real.sqrt R : ℝ) : ℂ) /
      ((t * Real.sqrt t : ℝ) : ℂ)) (Ioi 0) := by
    apply continuousOn_const.div (Complex.continuous_ofReal.comp (continuous_id.mul Real.continuous_sqrt)).continuousOn
    intro t ht
    exact Complex.ofReal_ne_zero.mpr (mul_pos ht (Real.sqrt_pos.2 ht)).ne'
  refine ⟨hε, ?_, ?_⟩
  · unfold besselPerturbationWindowExtension
    apply ContinuousOn.if _ _ (htail.mono inter_subset_left)
    · intro a ha
      have hmem : a ∈ frontier (Iic R) := ha.2
      have heq : a = R := by simpa only [frontier_Iic, mem_singleton_iff] using hmem
      rw [heq]
      exact (mul_div_cancel_right₀ (q R) (Complex.ofReal_ne_zero.mpr hwR.ne')).symm
    · have hset : Ioi (0 : ℝ) ∩ closure {t : ℝ | t ≤ R} = Ioc 0 R := by
        change Ioi (0 : ℝ) ∩ closure (Iic R) = Ioc 0 R
        rw [isClosed_Iic.closure_eq, Ioi_inter_Iic]
      rw [hset]
      exact hqc
  · intro t ht
    by_cases htR : t ≤ R
    · exact (bessel_perturbation_window_extension_eq R q htR).symm ▸ hqb t ⟨ht, htR⟩
    · have hwt : 0 < t * Real.sqrt t := mul_pos ht (Real.sqrt_pos.2 ht)
      have hh := hqb R ⟨hR, le_rfl⟩
      rw [besselPerturbationWindowExtension, if_neg htR, norm_div, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hwR, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwt]
      calc
        _ ≤ (ε / (R * Real.sqrt R)) * (R * Real.sqrt R) / (t * Real.sqrt t) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh hwR.le) hwt.le
        _ = _ := by rw [div_mul_cancel₀ _ hwR.ne']

noncomputable def besselPerturbationWindowSolution (upper : Bool) (R : ℝ) (q : ℝ → ℂ) : ℝ → ℂ :=
  besselPerturbationSolution upper (besselPerturbationWindowExtension R q)

noncomputable def besselPerturbationWindowRow (first upper : Bool) (R : ℝ) (q : ℝ → ℂ) : ℝ → ℂ :=
  besselPerturbationSolutionRow first upper (besselPerturbationWindowExtension R q)

/-- Actual finite-window existence: the constructed sum solves the original
input coefficient's equation throughout0<s<=R. -/
theorem bessel_perturbation_window_ode (upper : Bool) {R ε s : ℝ} {q : ℝ → ℂ}
    (hR : 0 < R) (hε : 0 ≤ ε) (hqc : ContinuousOn q (Ioc 0 R))
    (hqb : ∀ t ∈ Ioc 0 R, ‖q t‖ ≤ ε / (t * Real.sqrt t)) (hs : s ∈ Ioc 0 R) :
    deriv (deriv (besselPerturbationWindowSolution upper R q)) s =
      (besselMatchComparisonCoefficient s + q s) * besselPerturbationWindowSolution upper R q s := by
  have hd := bessel_perturbation_window_data hR hε hqc hqb
  change deriv (deriv (besselPerturbationSolution upper (besselPerturbationWindowExtension R q))) s = _
  rw [bessel_perturbation_solution_ode upper hd hs.1, bessel_perturbation_window_extension_eq R q hs.2]
  rfl

theorem bessel_perturbation_window_two_row_error (first upper : Bool) {R ε s : ℝ} {q : ℝ → ℂ}
    (hR : 0 < R) (hε : 0 ≤ ε) (hqc : ContinuousOn q (Ioc 0 R))
    (hqb : ∀ t ∈ Ioc 0 R, ‖q t‖ ≤ ε / (t * Real.sqrt t)) (hs : s ∈ Ioc 0 R) :
    ‖besselPerturbationWindowRow first upper R q s - besselPerturbationTermRow first upper q 0 s‖ ≤
      (4 * besselMatchColumnConstant ^ 3 * ε * Real.exp (4 * besselMatchColumnConstant ^ 2 * ε)) *
        besselMatchWeight first s := by
  exact bessel_perturbation_solution_two_row_error first upper (bessel_perturbation_window_data hR hε hqc hqb) hs.1

theorem bessel_perturbation_window_origin_units (first upper : Bool) {R ε : ℝ} {q : ℝ → ℂ}
    (hR : 0 < R) (hε : 0 ≤ ε) (hqc : ContinuousOn q (Ioc 0 R))
    (hqb : ∀ t ∈ Ioc 0 R, ‖q t‖ ≤ ε / (t * Real.sqrt t)) :
    Tendsto (fun s : ℝ => besselPerturbationWindowRow first upper R q s /
      (besselPerturbationLeading upper * (besselPerturbationOriginWeight first s : ℂ))) (𝓝[>] 0)
        (𝓝 (if first then (3 / 2 : ℂ) else 1)) :=
  bessel_perturbation_solution_origin_units first upper (bessel_perturbation_window_data hR hε hqc hqb)

/-- Ordered locality: values inside a window do not depend on any exterior extension. -/
theorem bessel_perturbation_term_locality (upper : Bool) {q r : ℝ → ℂ} {R : ℝ}
    (hqr : ∀ t ∈ Ioc 0 R, q t = r t) (n : ℕ) :
    ∀ s ∈ Ioc 0 R, besselPerturbationTerm upper q n s = besselPerturbationTerm upper r n s := by
  induction n with
  | zero => intro s _; rfl
  | succ n ih =>
    intro s hs
    unfold besselPerturbationTerm besselPerturbationGreenRow
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have htR : t ∈ Ioc 0 R := ⟨ht.1, ht.2.trans hs.2⟩
    dsimp only
    rw [hqr t htR, ih t htR]

theorem bessel_perturbation_solution_locality (upper : Bool) {q r : ℝ → ℂ} {R s : ℝ}
    (hqr : ∀ t ∈ Ioc 0 R, q t = r t) (hs : s ∈ Ioc 0 R) :
    besselPerturbationSolution upper q s = besselPerturbationSolution upper r s := by
  apply tsum_congr
  intro n
  exact bessel_perturbation_term_locality upper hqr n s hs

#print axioms bessel_perturbation_window_ode
#print axioms bessel_perturbation_window_two_row_error
#print axioms bessel_perturbation_window_origin_units

end RWZ
