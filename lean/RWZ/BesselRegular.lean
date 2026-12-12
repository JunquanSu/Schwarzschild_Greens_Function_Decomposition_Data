import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Canonical regular modified Bessel function I₁

The function is defined by its explicit factorial series, not by a bound or
an ODE existence premise. Source normalization: DLMF 10.25.2 at order one,
https://dlmf.nist.gov/10.25.E2 . Analytic and derivative arguments use the
pinned mathlib4 v4.19.0 power-series APIs. No later large-argument or
continuation statement is included in this module.
-/

namespace RWZ
open Complex Filter
open scoped Topology NNReal

/-- The exact coefficient of z^(2n+1) in canonical I₁. -/
noncomputable def besselRegularCoeff (n : ℕ) : ℂ :=
  ((2 : ℂ) ^ (2 * n + 1) * (n.factorial : ℂ) * ((n + 1).factorial : ℂ))⁻¹

/-- Canonical I₁, defined by its actual series. -/
noncomputable def besselI1 (z : ℂ) : ℂ :=
  ∑' n : ℕ, besselRegularCoeff n * z ^ (2 * n + 1)

/-- Shifted entire-series coefficients used to justify derivatives. -/
noncomputable def besselRegularAuxCoeff (k n : ℕ) : ℂ :=
  ((n.factorial : ℂ) * ((n + k + 1).factorial : ℂ))⁻¹

noncomputable def besselRegularAux (k : ℕ) (w : ℂ) : ℂ :=
  ∑' n : ℕ, besselRegularAuxCoeff k n * w ^ n

theorem bessel_aux_coeff_ne_zero (k n : ℕ) : besselRegularAuxCoeff k n ≠ 0 := by
  simp [besselRegularAuxCoeff, Nat.factorial_ne_zero]

theorem bessel_aux_coeff_succ (k n : ℕ) :
    besselRegularAuxCoeff k (n + 1) =
      besselRegularAuxCoeff k n / ((n + 1 : ℂ) * (n + k + 2 : ℂ)) := by
  unfold besselRegularAuxCoeff
  rw [show n + 1 + k + 1 = (n + k + 1) + 1 by omega]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring_nf

theorem bessel_aux_ratio (k n : ℕ) :
    ‖besselRegularAuxCoeff k (n + 1)‖ / ‖besselRegularAuxCoeff k n‖ =
      (1 / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + k + 2)) := by
  rw [bessel_aux_coeff_succ, norm_div, norm_mul]
  have hn := norm_ne_zero_iff.mpr (bessel_aux_coeff_ne_zero k n)
  have h₁ : ‖(n + 1 : ℂ)‖ = (n : ℝ) + 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using Complex.norm_natCast (n + 1)
  have h₂ : ‖(n + k + 2 : ℂ)‖ = (n : ℝ) + k + 2 := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using Complex.norm_natCast (n + k + 2)
  rw [h₁, h₂]
  have hp : (n : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
  have hq : (n : ℝ) + k + 2 ≠ 0 := ne_of_gt (by positivity)
  field_simp
  ring

theorem bessel_aux_radius (k : ℕ) :
    (FormalMultilinearSeries.ofScalars ℂ (besselRegularAuxCoeff k)).radius = ⊤ := by
  apply FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto
  · exact Filter.Eventually.of_forall (bessel_aux_coeff_ne_zero k)
  · simp_rw [bessel_aux_ratio]
    have h₂ : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + k + 2)) atTop (𝓝 0) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, add_assoc] using
        (tendsto_add_atTop_iff_nat (k + 2)).2 tendsto_one_div_atTop_nhds_zero_nat
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul h₂

theorem bessel_aux_analytic (k : ℕ) (w : ℂ) :
    AnalyticAt ℂ (besselRegularAux k) w := by
  have hp := (FormalMultilinearSeries.ofScalars ℂ (besselRegularAuxCoeff k)).hasFPowerSeriesOnBall
    (by simp [bessel_aux_radius])
  have ha := hp.analyticAt_of_mem (y := w) (by simp [bessel_aux_radius])
  change AnalyticAt ℂ (FormalMultilinearSeries.ofScalarsSum
    (besselRegularAuxCoeff k)) w at ha
  simpa only [FormalMultilinearSeries.ofScalarsSum_eq_tsum, smul_eq_mul,
    besselRegularAux] using ha

theorem bessel_aux_norm_summable (k : ℕ) (w : ℂ) :
    Summable (fun n : ℕ => ‖besselRegularAuxCoeff k n * w ^ n‖) := by
  have hs := (FormalMultilinearSeries.ofScalars ℂ (besselRegularAuxCoeff k)).summable_norm_apply
    (x := w) (by simp [bessel_aux_radius])
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hs

theorem bessel_aux_summable (k : ℕ) (w : ℂ) :
    Summable (fun n : ℕ => besselRegularAuxCoeff k n * w ^ n) :=
  (bessel_aux_norm_summable k w).of_norm

theorem bessel_aux_coeff_derivative (k n : ℕ) :
    besselRegularAuxCoeff k (n + 1) * (n + 1 : ℂ) =
      besselRegularAuxCoeff (k + 1) n := by
  unfold besselRegularAuxCoeff
  rw [show n + 1 + k + 1 = n + (k + 1) + 1 by omega, Nat.factorial_succ n]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv_rev]
  have hn : (n + 1 : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero n)
  field_simp [Nat.factorial_ne_zero, hn]
  ring

/-- A summable majorant on each fixed disk, derived from the proved infinite radius. -/
theorem bessel_aux_majorant (k : ℕ) (R : ℝ≥0) :
    Summable (fun n : ℕ => ‖besselRegularAuxCoeff k n‖ * (R : ℝ) ^ n) := by
  have hs := (FormalMultilinearSeries.ofScalars ℂ (besselRegularAuxCoeff k)).summable_norm_mul_pow
    (r := R) (by simp [bessel_aux_radius])
  simpa only [FormalMultilinearSeries.ofScalars_norm] using hs

theorem bessel_aux_hasDerivAt (k : ℕ) (w : ℂ) :
    HasDerivAt (besselRegularAux k) (besselRegularAux (k + 1) w) w := by
  let R : ℝ≥0 := ⟨‖w‖ + 1, by positivity⟩
  have hD := Complex.hasSum_deriv_of_summable_norm (bessel_aux_majorant k R)
    (z := w)
    (F := fun (n : ℕ) (z : ℂ) => besselRegularAuxCoeff k n * z ^ n)
    (U := Metric.ball 0 (R : ℝ))
    (fun n z _ => ((hasDerivAt_pow n z).const_mul _).differentiableAt.differentiableWithinAt)
    Metric.isOpen_ball
    (by
      intro n z hz
      rw [norm_mul, norm_pow]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hz))
    (by simp [R])
  have hzero : deriv (fun z : ℂ => besselRegularAuxCoeff k 0 * z ^ 0) w = 0 := by simp
  have hs : (∑' n : ℕ, deriv (fun z : ℂ => besselRegularAuxCoeff k n * z ^ n) w) =
      besselRegularAux (k + 1) w := by
    rw [hD.summable.tsum_eq_zero_add, hzero, zero_add]
    apply tsum_congr
    intro n
    rw [((hasDerivAt_pow (n + 1) w).const_mul _).deriv]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [← mul_assoc, bessel_aux_coeff_derivative]
  have heq : deriv (besselRegularAux k) w = besselRegularAux (k + 1) w := by
    exact hD.tsum_eq.symm.trans hs
  rw [← heq]
  exact (bessel_aux_analytic k w).differentiableAt.hasDerivAt

theorem bessel_aux_deriv (k : ℕ) :
    deriv (besselRegularAux k) = besselRegularAux (k + 1) :=
  funext fun w => (bessel_aux_hasDerivAt k w).deriv

theorem bessel_aux_coeff_shift (k n : ℕ) :
    (n + k + 2 : ℂ) * besselRegularAuxCoeff (k + 1) n =
      besselRegularAuxCoeff k n := by
  unfold besselRegularAuxCoeff
  rw [show n + (k + 1) + 1 = (n + k + 1) + 1 by omega,
    Nat.factorial_succ (n + k + 1)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn : (n + k + 2 : ℂ) ≠ 0 := by
    exact_mod_cast (by omega : n + k + 2 ≠ 0)
  rw [show (n + k + 1 + 1 : ℂ) = n + k + 2 by ring]
  field_simp [Nat.factorial_ne_zero, hn]
  ring

theorem bessel_aux_coeff_recurrence (n : ℕ) :
    besselRegularAuxCoeff 0 (n + 1) =
      2 * besselRegularAuxCoeff 1 (n + 1) + besselRegularAuxCoeff 2 n := by
  have hS := bessel_aux_coeff_shift 0 (n + 1)
  have hD := bessel_aux_coeff_derivative 1 n
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] at hS hD
  rw [← hS, ← hD]
  ring

/-- Exact summed coefficient recurrence, with all rearrangements justified by convergence. -/
theorem bessel_aux_recurrence (w : ℂ) :
    besselRegularAux 0 w = 2 * besselRegularAux 1 w + w * besselRegularAux 2 w := by
  have h₀ := (bessel_aux_summable 0 w).tsum_eq_zero_add
  have h₁ := (bessel_aux_summable 1 w).tsum_eq_zero_add
  have htail : Summable (fun n : ℕ => besselRegularAuxCoeff 1 (n + 1) * w ^ (n + 1)) :=
    (summable_nat_add_iff (f := fun n : ℕ => besselRegularAuxCoeff 1 n * w ^ n) 1).2
      (bessel_aux_summable 1 w)
  calc
    besselRegularAux 0 w = 1 + ∑' n : ℕ,
        besselRegularAuxCoeff 0 (n + 1) * w ^ (n + 1) := by
      simpa only [besselRegularAux, besselRegularAuxCoeff, Nat.factorial_zero,
        Nat.zero_add, Nat.factorial_one, Nat.cast_one, one_mul, inv_one, pow_zero] using h₀
    _ = 1 + ∑' n : ℕ, (2 * (besselRegularAuxCoeff 1 (n + 1) * w ^ (n + 1)) +
        w * (besselRegularAuxCoeff 2 n * w ^ n)) := by
      congr 1
      apply tsum_congr
      intro n
      rw [bessel_aux_coeff_recurrence, pow_succ]
      ring
    _ = 1 + (2 * (∑' n : ℕ, besselRegularAuxCoeff 1 (n + 1) * w ^ (n + 1)) +
        w * besselRegularAux 2 w) := by
      rw [(htail.mul_left 2).tsum_add ((bessel_aux_summable 2 w).mul_left w),
        tsum_mul_left, tsum_mul_left]
      rfl
    _ = 2 * besselRegularAux 1 w + w * besselRegularAux 2 w := by
      have hconst : besselRegularAuxCoeff 1 0 * w ^ 0 = (1 / 2 : ℂ) := by
        norm_num [besselRegularAuxCoeff]
      rw [show besselRegularAux 1 w = _ from h₁, hconst]
      ring

theorem bessel_regular_term (n : ℕ) (z : ℂ) :
    besselRegularCoeff n * z ^ (2 * n + 1) =
      (z / 2) * (besselRegularAuxCoeff 0 n * (z ^ 2 / 4) ^ n) := by
  have h₂ : (2 : ℂ) ^ (2 * n + 1) = 2 * (4 : ℂ) ^ n := by
    rw [pow_add, pow_mul]
    norm_num
    ring
  have hz : z ^ (2 * n + 1) = (z ^ 2) ^ n * z := by
    rw [pow_add, pow_mul, pow_one]
  simp only [besselRegularCoeff, besselRegularAuxCoeff, Nat.add_zero, h₂, hz,
    div_pow]
  field_simp [Nat.factorial_ne_zero]
  ring

theorem bessel_I1_eq_aux (z : ℂ) :
    besselI1 z = (z / 2) * besselRegularAux 0 (z ^ 2 / 4) := by
  unfold besselI1 besselRegularAux
  rw [← tsum_mul_left]
  exact tsum_congr fun n => bessel_regular_term n z

theorem bessel_I1_norm_summable (z : ℂ) :
    Summable (fun n : ℕ => ‖besselRegularCoeff n * z ^ (2 * n + 1)‖) := by
  simpa only [bessel_regular_term, norm_mul] using
    (bessel_aux_norm_summable 0 (z ^ 2 / 4)).mul_left ‖z / 2‖

theorem bessel_I1_summable (z : ℂ) :
    Summable (fun n : ℕ => besselRegularCoeff n * z ^ (2 * n + 1)) :=
  (bessel_I1_norm_summable z).of_norm

/-- The canonical factorial quotient series converges to the defined function. -/
theorem bessel_I1_hasSum (z : ℂ) :
    HasSum (fun n : ℕ => z ^ (2 * n + 1) /
      ((2 : ℂ) ^ (2 * n + 1) * (n.factorial : ℂ) * ((n + 1).factorial : ℂ))) (besselI1 z) := by
  convert (bessel_I1_summable z).hasSum using 1
  funext n
  simp only [besselRegularCoeff, div_eq_mul_inv]
  ring

theorem bessel_aux_zero (k : ℕ) :
    besselRegularAux k 0 = besselRegularAuxCoeff k 0 := by
  have heq : besselRegularAux k =
      FormalMultilinearSeries.ofScalarsSum (besselRegularAuxCoeff k) := by
    simp only [besselRegularAux, FormalMultilinearSeries.ofScalarsSum_eq_tsum, smul_eq_mul]
    rfl
  rw [heq, FormalMultilinearSeries.ofScalarsSum_zero, smul_eq_mul, mul_one]

theorem bessel_I1_analytic (z : ℂ) : AnalyticAt ℂ besselI1 z := by
  have hq : AnalyticAt ℂ (fun z : ℂ => z ^ 2 / 4) z :=
    (analyticAt_id.pow 2).div analyticAt_const (by norm_num)
  have hp : AnalyticAt ℂ (fun z : ℂ => z / 2) z :=
    analyticAt_id.div analyticAt_const (by norm_num)
  have hi := hp.mul ((bessel_aux_analytic 0 (z ^ 2 / 4)).comp'
    (f := fun z : ℂ => z ^ 2 / 4) hq)
  change AnalyticAt ℂ (fun z : ℂ => (z / 2) * besselRegularAux 0 (z ^ 2 / 4)) z at hi
  simpa only [← bessel_I1_eq_aux] using hi

theorem bessel_I1_entire : AnalyticOnNhd ℂ besselI1 Set.univ :=
  fun z _ => bessel_I1_analytic z

theorem bessel_I1_regular_normalization :
    Tendsto (fun z : ℂ => besselI1 z / z) (𝓝[≠] 0) (𝓝 (1 / 2 : ℂ)) := by
  have hc : ContinuousAt (fun z : ℂ => (1 / 2 : ℂ) * besselRegularAux 0 (z ^ 2 / 4)) 0 := by
    exact continuousAt_const.mul ((bessel_aux_analytic 0 ((0 : ℂ) ^ 2 / 4)).continuousAt.comp
      (f := fun z : ℂ => z ^ 2 / 4)
      (by fun_prop : ContinuousAt (fun z : ℂ => z ^ 2 / 4) 0))
  have hz : (1 / 2 : ℂ) * besselRegularAux 0 (0 ^ 2 / 4) = 1 / 2 := by
    simp [bessel_aux_zero, besselRegularAuxCoeff]
  have ht := hc.tendsto
  rw [hz] at ht
  apply (ht.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hne : z ≠ 0 := hz
  rw [bessel_I1_eq_aux]
  field_simp
  ring

noncomputable def besselI1First (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * besselRegularAux 0 (z ^ 2 / 4) +
    (z ^ 2 / 4) * besselRegularAux 1 (z ^ 2 / 4)

noncomputable def besselI1Second (z : ℂ) : ℂ :=
  (3 * z / 4) * besselRegularAux 1 (z ^ 2 / 4) +
    (z ^ 3 / 8) * besselRegularAux 2 (z ^ 2 / 4)

theorem bessel_quadratic_hasDerivAt (z : ℂ) :
    HasDerivAt (fun z : ℂ => z ^ 2 / 4) (z / 2) z := by
  convert (hasDerivAt_pow 2 z).div_const (4 : ℂ) using 1
  norm_num
  ring

theorem bessel_I1_hasDerivAt (z : ℂ) :
    HasDerivAt besselI1 (besselI1First z) z := by
  have hA := (bessel_aux_hasDerivAt 0 (z ^ 2 / 4)).comp z (bessel_quadratic_hasDerivAt z)
  have h := ((hasDerivAt_id z).div_const 2).mul hA
  rw [show besselI1 = (fun z : ℂ => (z / 2) * besselRegularAux 0 (z ^ 2 / 4)) from
    funext bessel_I1_eq_aux]
  convert h using 1
  dsimp [besselI1First]
  ring

theorem bessel_I1First_hasDerivAt (z : ℂ) :
    HasDerivAt besselI1First (besselI1Second z) z := by
  have hA₀ := (bessel_aux_hasDerivAt 0 (z ^ 2 / 4)).comp z (bessel_quadratic_hasDerivAt z)
  have hA₁ := (bessel_aux_hasDerivAt 1 (z ^ 2 / 4)).comp z (bessel_quadratic_hasDerivAt z)
  have h := (hA₀.const_mul (1 / 2 : ℂ)).add ((bessel_quadratic_hasDerivAt z).mul hA₁)
  convert h using 1
  dsimp [besselI1First, besselI1Second]
  ring

theorem bessel_I1_deriv : deriv besselI1 = besselI1First :=
  funext fun z => (bessel_I1_hasDerivAt z).deriv

theorem bessel_I1_deriv_two : deriv (deriv besselI1) = besselI1Second := by
  rw [bessel_I1_deriv]
  exact funext fun z => (bessel_I1First_hasDerivAt z).deriv

/-- The classical modified Bessel equation holds for the actual entire series at every complex z. -/
theorem bessel_I1_modified_bessel_ode (z : ℂ) :
    z ^ 2 * deriv (deriv besselI1) z + z * deriv besselI1 z -
      (z ^ 2 + 1) * besselI1 z = 0 := by
  rw [bessel_I1_deriv_two, bessel_I1_deriv, bessel_I1_eq_aux]
  unfold besselI1First besselI1Second
  rw [bessel_aux_recurrence (z ^ 2 / 4)]
  ring

theorem bessel_regular_coeff_zero : besselRegularCoeff 0 = (1 / 2 : ℂ) := by
  norm_num [besselRegularCoeff]

theorem bessel_regular_coeff_one : besselRegularCoeff 1 = (1 / 16 : ℂ) := by
  norm_num [besselRegularCoeff]

theorem bessel_regular_coeff_two : besselRegularCoeff 2 = (1 / 384 : ℂ) := by
  norm_num [besselRegularCoeff, Nat.factorial_succ]

theorem bessel_I1_zero : besselI1 0 = 0 := by
  simp [besselI1]

end RWZ
