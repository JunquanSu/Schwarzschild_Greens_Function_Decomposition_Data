import RWZ.BesselRegular
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-!
# Actual logarithmic second Bessel solution

Source: DLMF10.31.1 at n=1 and DLMF5.4.14. The unshifted
auxiliary below is not yet identified with the unit solution at infinity.
Ordered Wronskian convention is f*g' - f'*g; DLMF10.28.2 prints W[K,I].
-/

namespace RWZ
open Complex Filter
open scoped Topology NNReal

noncomputable def besselSecondH : ℕ → ℝ
  | 0 => 0
  | n + 1 => besselSecondH n + 1 / (n + 1 : ℝ)

theorem bessel_second_H_nonneg (n : ℕ) : 0 ≤ besselSecondH n := by
  induction n with
  | zero => rfl
  | succ n ih => exact add_nonneg ih (by positivity)

theorem bessel_second_H_le (n : ℕ) : besselSecondH n ≤ n := by
  induction n with
  | zero => norm_num [besselSecondH]
  | succ n ih =>
    have h : (1 : ℝ) / (n + 1) ≤ 1 := by
      apply (div_le_one (by positivity)).2
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    simp only [besselSecondH, Nat.cast_add, Nat.cast_one]
    linarith

noncomputable def besselSecondWeight (n : ℕ) : ℝ :=
  besselSecondH n + besselSecondH (n + 1)

theorem bessel_second_weight_nonneg (n : ℕ) : 0 ≤ besselSecondWeight n :=
  add_nonneg (bessel_second_H_nonneg n) (bessel_second_H_nonneg (n + 1))

theorem bessel_second_weight_le (n : ℕ) : besselSecondWeight n ≤ 2 * (n + 1 : ℝ) := by
  have h := bessel_second_H_le n
  have h' := bessel_second_H_le (n + 1)
  simp only [Nat.cast_add, Nat.cast_one] at h'
  unfold besselSecondWeight
  linarith

theorem bessel_second_nat_bound (n : ℕ) : (n : ℝ) + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith

noncomputable def besselSecondCoeff (j n : ℕ) : ℂ :=
  besselRegularAuxCoeff j n * (besselSecondWeight (n + j) : ℂ)

noncomputable def besselSecondSeries (j : ℕ) (w : ℂ) : ℂ :=
  ∑' n : ℕ, besselSecondCoeff j n * w ^ n

theorem bessel_second_coeff_bound (j n : ℕ) :
    ‖besselSecondCoeff j n‖ ≤
      (2 * (j + 1 : ℝ)) * ‖besselRegularAuxCoeff j n‖ * 2 ^ n := by
  have hw := bessel_second_weight_le (n + j)
  have hn := bessel_second_nat_bound n
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  simp only [Nat.cast_add] at hw
  have h : besselSecondWeight (n + j) ≤ 2 * (j + 1 : ℝ) * 2 ^ n := by
    nlinarith
  simp only [besselSecondCoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (bessel_second_weight_nonneg _)]
  calc
    _ ≤ ‖besselRegularAuxCoeff j n‖ * (2 * (j + 1 : ℝ) * 2 ^ n) :=
      mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by ring

theorem bessel_second_majorant (j : ℕ) (R : ℝ≥0) :
    Summable (fun n : ℕ => ‖besselSecondCoeff j n‖ * (R : ℝ) ^ n) := by
  have hs := (bessel_aux_majorant j (2 * R)).mul_left (2 * (j + 1 : ℝ))
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ hs
  intro n
  have h := mul_le_mul_of_nonneg_right (bessel_second_coeff_bound j n)
    (pow_nonneg R.coe_nonneg n)
  simpa only [NNReal.coe_mul, NNReal.coe_ofNat, mul_pow, mul_assoc] using h

theorem bessel_second_radius (j : ℕ) :
    (FormalMultilinearSeries.ofScalars ℂ (besselSecondCoeff j)).radius = ⊤ := by
  apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
  intro R
  simpa only [FormalMultilinearSeries.ofScalars_norm] using bessel_second_majorant j R

theorem bessel_second_series_analytic (j : ℕ) (w : ℂ) :
    AnalyticAt ℂ (besselSecondSeries j) w := by
  have hp := (FormalMultilinearSeries.ofScalars ℂ (besselSecondCoeff j)).hasFPowerSeriesOnBall
    (by simp [bessel_second_radius])
  have ha := hp.analyticAt_of_mem (y := w) (by simp [bessel_second_radius])
  change AnalyticAt ℂ (FormalMultilinearSeries.ofScalarsSum (besselSecondCoeff j)) w at ha
  simpa only [FormalMultilinearSeries.ofScalarsSum_eq_tsum, smul_eq_mul,
    besselSecondSeries] using ha

theorem bessel_second_series_norm_summable (j : ℕ) (w : ℂ) :
    Summable (fun n : ℕ => ‖besselSecondCoeff j n * w ^ n‖) := by
  have hs := (FormalMultilinearSeries.ofScalars ℂ (besselSecondCoeff j)).summable_norm_apply
    (x := w) (by simp [bessel_second_radius])
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using hs

theorem bessel_second_series_summable (j : ℕ) (w : ℂ) :
    Summable (fun n : ℕ => besselSecondCoeff j n * w ^ n) :=
  (bessel_second_series_norm_summable j w).of_norm

theorem bessel_second_coeff_derivative (j n : ℕ) :
    besselSecondCoeff j (n + 1) * (n + 1 : ℂ) = besselSecondCoeff (j + 1) n := by
  unfold besselSecondCoeff
  rw [show n + 1 + j = n + (j + 1) by omega]
  rw [mul_right_comm, bessel_aux_coeff_derivative]

theorem bessel_second_series_hasDerivAt (j : ℕ) (w : ℂ) :
    HasDerivAt (besselSecondSeries j) (besselSecondSeries (j + 1) w) w := by
  let R : ℝ≥0 := ⟨‖w‖ + 1, by positivity⟩
  have hD := Complex.hasSum_deriv_of_summable_norm (bessel_second_majorant j R)
    (z := w)
    (F := fun (n : ℕ) (z : ℂ) => besselSecondCoeff j n * z ^ n)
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
  have hs : (∑' n : ℕ, deriv (fun z : ℂ => besselSecondCoeff j n * z ^ n) w) =
      besselSecondSeries (j + 1) w := by
    rw [hD.summable.tsum_eq_zero_add]
    simp only [pow_zero, deriv_const, zero_add]
    apply tsum_congr
    intro n
    rw [((hasDerivAt_pow (n + 1) w).const_mul _).deriv]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [← mul_assoc, bessel_second_coeff_derivative]
  have heq : deriv (besselSecondSeries j) w = besselSecondSeries (j + 1) w :=
    hD.tsum_eq.symm.trans hs
  rw [← heq]
  exact (bessel_second_series_analytic j w).differentiableAt.hasDerivAt

theorem bessel_second_series_zero (j : ℕ) :
    besselSecondSeries j 0 = besselSecondCoeff j 0 := by
  have heq : besselSecondSeries j =
      FormalMultilinearSeries.ofScalarsSum (besselSecondCoeff j) := by
    simp only [FormalMultilinearSeries.ofScalarsSum_eq_tsum, smul_eq_mul]
    rfl
  rw [heq, FormalMultilinearSeries.ofScalarsSum_zero, smul_eq_mul, mul_one]

theorem bessel_second_weight_succ (n : ℕ) :
    (besselSecondWeight (n + 1) : ℂ) = (besselSecondWeight n : ℂ) +
      (n + 1 : ℂ)⁻¹ + (n + 2 : ℂ)⁻¹ := by
  have h : besselSecondWeight (n + 1) = besselSecondWeight n +
      (n + 1 : ℝ)⁻¹ + (n + 2 : ℝ)⁻¹ := by
    simp only [besselSecondWeight, besselSecondH, Nat.cast_add, Nat.cast_one,
      one_div]
    ring_nf
  rw [h]
  push_cast
  ring

theorem bessel_second_coeff_source (n : ℕ) :
    (n + 2 : ℂ) * besselSecondCoeff 1 n = besselSecondCoeff 0 n +
      2 * besselRegularAuxCoeff 1 n + besselRegularAuxCoeff 0 (n + 1) := by
  have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hn' : (n + 2 : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
  have hA : (n + 2 : ℂ) * besselRegularAuxCoeff 1 n = besselRegularAuxCoeff 0 n := by
    simpa only [Nat.cast_zero, add_zero] using bessel_aux_coeff_shift 0 n
  have hD : besselRegularAuxCoeff 0 (n + 1) = besselRegularAuxCoeff 1 n / (n + 1 : ℂ) :=
    (eq_div_iff hn).2 (bessel_aux_coeff_derivative 0 n)
  simp only [besselSecondCoeff, Nat.add_zero]
  rw [bessel_second_weight_succ, ← hA, hD]
  field_simp
  ring

theorem bessel_second_euler_hasSum (w : ℂ) :
    HasSum (fun n : ℕ => (n : ℂ) * besselSecondCoeff 1 n * w ^ n)
      (w * besselSecondSeries 2 w) := by
  apply (hasSum_nat_add_iff' 1).1
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero]
  convert ((bessel_second_series_summable 2 w).hasSum.mul_left w) using 1
  funext n
  rw [pow_succ, ← bessel_second_coeff_derivative 1 n]
  push_cast
  ring

theorem bessel_second_series_source (w : ℂ) :
    w ^ 2 * besselSecondSeries 2 w + 2 * w * besselSecondSeries 1 w -
      w * besselSecondSeries 0 w =
        2 * w * besselRegularAux 1 w + besselRegularAux 0 w - 1 := by
  have hL := ((bessel_second_euler_hasSum w).add
    ((bessel_second_series_summable 1 w).hasSum.mul_left 2)).mul_left w
  have htail : HasSum (fun n : ℕ => besselRegularAuxCoeff 0 (n + 1) * w ^ (n + 1))
      (besselRegularAux 0 w - 1) := by
    have h := (hasSum_nat_add_iff' (f := fun n : ℕ => besselRegularAuxCoeff 0 n * w ^ n) 1).2
      (bessel_aux_summable 0 w).hasSum
    simpa only [Finset.sum_range_one, besselRegularAuxCoeff, Nat.factorial_zero,
      Nat.zero_add, Nat.factorial_one, Nat.cast_one, one_mul, inv_one, pow_zero] using h
  have hR := (((bessel_second_series_summable 0 w).hasSum.mul_left w).add
    ((bessel_aux_summable 1 w).hasSum.mul_left (2 * w))).add htail
  have hTerms : (fun n : ℕ => w * ((n : ℂ) * besselSecondCoeff 1 n * w ^ n +
      2 * (besselSecondCoeff 1 n * w ^ n))) =
      (fun n : ℕ => (w * (besselSecondCoeff 0 n * w ^ n) +
        (2 * w) * (besselRegularAuxCoeff 1 n * w ^ n)) +
          besselRegularAuxCoeff 0 (n + 1) * w ^ (n + 1)) := by
    funext n
    have h := bessel_second_coeff_source n
    calc
      _ = ((n + 2 : ℂ) * besselSecondCoeff 1 n) * w ^ (n + 1) := by rw [pow_succ]; ring
      _ = _ := by rw [h, pow_succ]; ring
  rw [hTerms] at hL
  have h := hL.unique hR
  change w * (w * besselSecondSeries 2 w + 2 * besselSecondSeries 1 w) =
    w * besselSecondSeries 0 w + 2 * w * besselRegularAux 1 w +
      (besselRegularAux 0 w - 1) at h
  linear_combination h

end RWZ
