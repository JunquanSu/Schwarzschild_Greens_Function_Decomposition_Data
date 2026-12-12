import RWZ.ComplexHorizonLocal
import RWZ.ComplexHorizonStateAnalytic

namespace RWZ
open Set MeasureTheory Filter Metric
open scoped Topology

/-- Continuous cutoff, exactly one below M and zero above M+1. -/
noncomputable def complexHorizonTailCut (M X : ℝ) : ℝ := min 1 (max 0 (M+1-X))

noncomputable def complexHorizonTailPotential (V : ℝ → ℝ) (M X : ℝ) : ℝ :=
  V X*complexHorizonTailCut M X

theorem complex_horizon_tail_cut_bounds (M X : ℝ) :
    0 ≤ complexHorizonTailCut M X ∧ complexHorizonTailCut M X ≤ 1 := by
  exact ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

theorem complex_horizon_tail_left (V : ℝ → ℝ) {M X : ℝ} (hX : X ≤ M) :
    complexHorizonTailPotential V M X = V X := by
  have he : complexHorizonTailCut M X = 1 := by
    unfold complexHorizonTailCut
    rw [max_eq_right (by linarith),min_eq_left (by linarith)]
  simp [complexHorizonTailPotential,he]

theorem complex_horizon_tail_right (V : ℝ → ℝ) {M X : ℝ} (hX : M+1 ≤ X) :
    complexHorizonTailPotential V M X = 0 := by
  have he : complexHorizonTailCut M X = 0 := by
    unfold complexHorizonTailCut
    rw [max_eq_left (by linarith),min_eq_right (by norm_num)]
  simp [complexHorizonTailPotential,he]

theorem complex_horizon_tail_continuous {V : ℝ → ℝ} (hV : Continuous V) (M : ℝ) :
    Continuous (complexHorizonTailPotential V M) := by
  unfold complexHorizonTailPotential complexHorizonTailCut
  fun_prop

theorem complex_horizon_tail_bound (V : ℝ → ℝ) (M X : ℝ) :
    |complexHorizonTailPotential V M X| ≤ |V X| := by
  rw [complexHorizonTailPotential,abs_mul,abs_of_nonneg (complex_horizon_tail_cut_bounds M X).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (complex_horizon_tail_cut_bounds M X).2

theorem complex_horizon_tail_integrable {V : ℝ → ℝ} (hV : Integrable V) (M : ℝ) :
    Integrable (complexHorizonTailPotential V M) := by
  have hc : Continuous (complexHorizonTailCut M) := by unfold complexHorizonTailCut; fun_prop
  apply hV.abs.mono' (hV.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  apply Eventually.of_forall
  intro X
  change ‖complexHorizonTailPotential V M X‖ ≤ |V X|
  simpa only [Real.norm_eq_abs] using complex_horizon_tail_bound V M X

theorem complex_horizon_tail_mass_atBot {V : ℝ → ℝ} (hV : Integrable V) :
    Tendsto (fun M => potentialMass (complexHorizonTailPotential V M)) atBot (𝓝 0) := by
  have hm (M : ℝ) : AEStronglyMeasurable (fun X => |complexHorizonTailPotential V M X|) :=
    (complex_horizon_tail_integrable hV M).abs.aestronglyMeasurable
  have hb (M X : ℝ) : ‖|complexHorizonTailPotential V M X|‖ ≤ |V X| := by
    simpa using complex_horizon_tail_bound V M X
  have hl (X : ℝ) : Tendsto (fun M => |complexHorizonTailPotential V M X|) atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot (X-1)] with M hM
    rw [complex_horizon_tail_right V (by linarith : M+1 ≤ X),abs_zero]
  have ht := tendsto_integral_filter_of_dominated_convergence (fun X => |V X|)
    (Eventually.of_forall hm) (Eventually.of_forall (fun M => Eventually.of_forall (hb M)))
    hV.abs (Eventually.of_forall hl)
  simpa only [potentialMass,integral_zero] using ht

/-- Smallness is achieved by an actual continuous left-tail potential,
without a global high-frequency restriction on z. -/
theorem complex_horizon_tail_small {V : ℝ → ℝ} (hV : Integrable V)
    {z : ℂ} (hz : z ≠ 0) :
    ∃ M : ℝ, potentialMass (complexHorizonTailPotential V M) < ‖z‖ := by
  exact ((complex_horizon_tail_mass_atBot hV).eventually_lt_const (norm_pos_iff.mpr hz)).exists

theorem complex_horizon_tail_small_before {V : ℝ → ℝ} (hV : Integrable V)
    {z : ℂ} (hz : z ≠ 0) (B : ℝ) :
    ∃ M : ℝ, M < B ∧ potentialMass (complexHorizonTailPotential V M) < ‖z‖ := by
  exact ((eventually_lt_atBot B).and
    ((complex_horizon_tail_mass_atBot hV).eventually_lt_const (norm_pos_iff.mpr hz))).exists

/-- The cutoff is fixed on a whole parameter neighborhood. Its true radial
state is physical on X<M, and analytic in z without differentiating a
parameter-dependent choice of cutoff. -/
theorem complex_horizon_tail_state {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 < z.re) (hV : Integrable V) (hVc : Continuous V)
    (M : ℝ) (hs : potentialMass (complexHorizonTailPotential V M) < ‖z‖) :
    (∀ X < M, HasDerivAt (deriv (complexHorizonIN (complexHorizonTailPotential V M) z))
      ((z^2+(V X:ℂ))*complexHorizonIN (complexHorizonTailPotential V M) z X) X) ∧
    Tendsto (fun X => complexHorizonIN (complexHorizonTailPotential V M) z X/
      Complex.exp (z*(X:ℂ))) atBot (𝓝 1) ∧
    Tendsto (fun X => deriv (complexHorizonIN (complexHorizonTailPotential V M) z) X/
      (z*Complex.exp (z*(X:ℂ)))) atBot (𝓝 1) ∧
    (∀ X, AnalyticAt ℂ (fun v => (complexHorizonIN (complexHorizonTailPotential V M) v X,
      deriv (complexHorizonIN (complexHorizonTailPotential V M) v) X)) z) := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hi := complex_horizon_tail_integrable hV M
  have hc := complex_horizon_tail_continuous hVc M
  refine ⟨?_,complex_horizon_in_unit_boundary hz.le hz0 hi hs,
    complex_horizon_in_derivative_unit_boundary hz.le hz0 hi hs hc,?_⟩
  · intro X hX
    have hh := complex_horizon_in_second_derivative hz.le hz0 hi hs hc X
    rwa [complex_horizon_tail_left V hX.le] at hh
  · intro X
    exact (((complex_horizon_in_holomorphic hi X).prodMk
      (complex_horizon_derivative_holomorphic hi hc X)).analyticOnNhd
        (complex_horizon_domain_open _)) z ⟨hz,hs⟩

/-- Identification of a true local physical solution with a constructed
tail Jost column. Only the actual ODE and both actual unit boundaries are
requested of f; no target estimate or equality is assumed. -/
theorem complex_horizon_tail_identify {z : ℂ} {V : ℝ → ℝ} {f : ℝ → ℂ}
    (hz : 0 < z.re) (hV : Integrable V) (hVc : Continuous V)
    (M : ℝ) (hs : potentialMass (complexHorizonTailPotential V M) < ‖z‖)
    (hfd : ∀ X < M, HasDerivAt f (deriv f X) X)
    (hfdd : ∀ X < M, HasDerivAt (deriv f) ((z^2+(V X:ℂ))*f X) X)
    (hfunit : Tendsto (fun X => f X/Complex.exp (z*(X:ℂ))) atBot (𝓝 1))
    (hfpunit : Tendsto (fun X => deriv f X/(z*Complex.exp (z*(X:ℂ)))) atBot (𝓝 1)) :
    EqOn f (complexHorizonIN (complexHorizonTailPotential V M) z) (Iio M) := by
  apply complex_horizon_in_ode_unique_left hz (complex_horizon_tail_integrable hV M) hs
    (complex_horizon_tail_continuous hVc M) M hfd _ hfunit hfpunit
  intro X hX
  rw [complex_horizon_tail_left V hX.le]
  exact hfdd X hX

theorem physical_complex_horizon_tail_small (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {z : ℂ} (hz : 0 < z.re) :
    ∃ M : ℝ, potentialMass (complexHorizonTailPotential (physicalPotential p ell) M) < ‖z‖ := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  exact complex_horizon_tail_small (physical_potential_properties p ell hell).2.1 hz0

/-- Two different admissible cutoffs define the SAME physical horizon germ.
This is actual ODE/boundary uniqueness, not a choice-dependent definition. -/
theorem complex_horizon_tail_compatible {z : ℂ} {V : ℝ → ℝ}
    (hz : 0 < z.re) (hV : Integrable V) (hVc : Continuous V) (M1 M2 : ℝ)
    (hs1 : potentialMass (complexHorizonTailPotential V M1) < ‖z‖)
    (hs2 : potentialMass (complexHorizonTailPotential V M2) < ‖z‖) :
    EqOn (complexHorizonIN (complexHorizonTailPotential V M2) z)
      (complexHorizonIN (complexHorizonTailPotential V M1) z) (Iio (min M1 M2)) := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hi1 := complex_horizon_tail_integrable hV M1
  have hi2 := complex_horizon_tail_integrable hV M2
  have hc1 := complex_horizon_tail_continuous hVc M1
  have hc2 := complex_horizon_tail_continuous hVc M2
  apply complex_horizon_in_ode_unique_left hz hi1 hs1 hc1 (min M1 M2)
  · intro X _
    exact (complex_horizon_in_derivative hz.le hz0 hi2 hs2 hc2 X).differentiableAt.hasDerivAt
  · intro X hX
    have h1 : X ≤ M1 := (lt_of_lt_of_le hX (min_le_left _ _)).le
    have h2 : X ≤ M2 := (lt_of_lt_of_le hX (min_le_right _ _)).le
    have hh := complex_horizon_in_second_derivative hz.le hz0 hi2 hs2 hc2 X
    rw [complex_horizon_tail_left V h1,complex_horizon_tail_left V h2] at *
    exact hh
  · exact complex_horizon_in_unit_boundary hz.le hz0 hi2 hs2
  · exact complex_horizon_in_derivative_unit_boundary hz.le hz0 hi2 hs2 hc2

end RWZ
