import RWZ.StaticInfinityState
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Polynomial.Basic

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 2000000

theorem static_infinity_rho_first_limit :
    Tendsto (fun x => (exteriorRho x-1)/exteriorRho x) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub (static_infinity_rho_inv_limit 1 (by decide))
  simp only [pow_one,sub_zero] at h
  apply h.congr'
  apply Eventually.of_forall
  intro x
  have hr : exteriorRho x ≠ 0 := ne_of_gt (by have := exterior_rho_gt_one x; linarith)
  field_simp

theorem static_infinity_rho_inverse_derivative (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => (exteriorRho y^n)⁻¹)
      (-(n:ℝ)*((exteriorRho x-1)/exteriorRho x)/(exteriorRho x^(n+1))) x := by
  have hr : exteriorRho x ≠ 0 := ne_of_gt (by have := exterior_rho_gt_one x; linarith)
  convert ((exterior_rho_derivative x).pow n).inv (pow_ne_zero _ hr) using 1
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
    simp only [pow_add,pow_succ]
    ring

private theorem tail_ratio_algebra (r p n a : ℝ) (hr : r ≠ 0) (hr1 : r-1 ≠ 0)
    (hp : p ≠ 0) (hn : n ≠ 0) (ha : a ≠ 0) :
    1/(n*(p/a)^2*((r-1)/r)) = (-(p^2)⁻¹)/(-n*((r-1)/r)/a^2) := by
  field_simp
  <;> ring

/-- Tail normalization follows from the polynomial leading limit and the
proved improper integral, by L'Hopital; it is never an input boundary state. -/
theorem static_infinity_tail_normalized {P : ℝ → ℝ} (hc : Continuous P)
    (hp : ∀ x, exteriorRho x^3 ≤ P x) (ell : ℕ) {C : ℝ} (hC : 0 < C)
    (hlead : Tendsto (fun x => P x/exteriorRho x^(ell+1)) atTop (𝓝 C)) :
    Tendsto (fun x => exteriorRho x^(2*ell+1)*staticInfinityTail P x) atTop
      (𝓝 (1/(((2*ell+1:ℕ):ℝ)*C^2))) := by
  have hpos : ∀ x, 0 < P x := fun x => lt_of_lt_of_le
    (pow_pos (by have := exterior_rho_gt_one x; linarith) _) (hp x)
  have hdiv := (tendsto_const_nhds (x:=(1:ℝ))).div
    (((tendsto_const_nhds (x:=((2*ell+1:ℕ):ℝ))).mul (hlead.pow 2)).mul static_infinity_rho_first_limit)
    (show (((2*ell+1:ℕ):ℝ)*C^2)*1 ≠ 0 by positivity)
  simp only [mul_one] at hdiv
  have heq : (fun x => 1/((((2*ell+1:ℕ):ℝ)*(P x/exteriorRho x^(ell+1))^2)*
      ((exteriorRho x-1)/exteriorRho x))) =
      (fun x => (-(P x^2)⁻¹)/
        (-((2*ell+1:ℕ):ℝ)*((exteriorRho x-1)/exteriorRho x)/exteriorRho x^(2*ell+1+1))) := by
    funext x
    have hr := exterior_rho_gt_one x
    have hr0 : exteriorRho x ≠ 0 := by linarith
    have hr1 : exteriorRho x-1 ≠ 0 := by linarith
    have hpow : exteriorRho x^(2*ell+1+1) = (exteriorRho x^(ell+1))^2 := by
      rw [←pow_mul]
      congr 1
      omega
    rw [hpow]
    have hn : ((2*ell+1:ℕ):ℝ) ≠ 0 := by positivity
    exact tail_ratio_algebra _ _ _ _ hr0 hr1 (hpos x).ne' hn (pow_ne_zero _ hr0)
  change Tendsto (fun x => 1/((((2*ell+1:ℕ):ℝ)*(P x/exteriorRho x^(ell+1))^2)*
      ((exteriorRho x-1)/exteriorRho x))) atTop _ at hdiv
  rw [heq] at hdiv
  have h := HasDerivAt.lhopital_zero_atTop
    (Eventually.of_forall (static_infinity_tail_derivative hc hp))
    (Eventually.of_forall (static_infinity_rho_inverse_derivative (2*ell+1)))
    (Eventually.of_forall (fun x => show
      -((2*ell+1:ℕ):ℝ)*((exteriorRho x-1)/exteriorRho x)/exteriorRho x^(2*ell+1+1) ≠ 0 by
        have hr := exterior_rho_gt_one x
        exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by positivity))
          (div_ne_zero (by linarith) (by linarith))) (pow_ne_zero _ (by linarith))))
    (static_infinity_tail_limit hc hp) (static_infinity_rho_inv_limit _ (by omega)) hdiv
  simpa only [div_inv_eq_mul,mul_comm] using h

theorem static_infinity_field_normalized {P : ℝ → ℝ} (hc : Continuous P)
    (hp : ∀ x, exteriorRho x^3 ≤ P x) (ell : ℕ) {C : ℝ} (hC : 0 < C)
    (hlead : Tendsto (fun x => P x/exteriorRho x^(ell+1)) atTop (𝓝 C)) :
    Tendsto (fun x => exteriorRho x^ell*staticInfinityField P (((2*ell+1:ℕ):ℝ)*C) x)
      atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x:=(((2*ell+1:ℕ):ℝ)*C))).mul hlead).mul (static_infinity_tail_normalized hc hp ell hC hlead)
  have he : (((2*ell+1:ℕ):ℝ)*C)*C*(1/(((2*ell+1:ℕ):ℝ)*C^2)) = 1 := by field_simp; ring
  rw [he] at h
  apply h.congr'
  apply Eventually.of_forall
  intro x
  have hr : exteriorRho x ≠ 0 := ne_of_gt (by have := exterior_rho_gt_one x; linarith)
  dsimp [staticInfinityField]
  have hh : exteriorRho x^(2*ell+1) = exteriorRho x^ell*exteriorRho x^(ell+1) := by
    rw [←pow_add]
    congr 1
    omega
  rw [hh]
  field_simp
  <;> ring

theorem static_infinity_field_derivative_decay {P : ℝ → ℝ}
    (hd : ∀ x, DifferentiableAt ℝ P x) (hp : ∀ x, exteriorRho x^3 ≤ P x)
    (ell : ℕ) {C D : ℝ} (hC : 0 < C)
    (hlead : Tendsto (fun x => P x/exteriorRho x^(ell+1)) atTop (𝓝 C))
    (hfirst : Tendsto (fun x => deriv P x/exteriorRho x^ell) atTop (𝓝 D)) (K : ℝ) :
    Tendsto (deriv (staticInfinityField P K)) atTop (𝓝 0) := by
  have hc : Continuous P := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have h := (((hfirst.mul (static_infinity_tail_normalized hc hp ell hC hlead)).sub
    (hlead.inv₀ hC.ne')).const_mul K).mul (static_infinity_rho_inv_limit (ell+1) (by omega))
  simp only [mul_zero] at h
  apply h.congr'
  apply Eventually.of_forall
  intro x
  dsimp only
  rw [(static_infinity_field_derivative hd hp K x).deriv]
  dsimp [staticInfinityFirst]
  have hr : exteriorRho x ≠ 0 := ne_of_gt (by have := exterior_rho_gt_one x; linarith)
  have hP : P x ≠ 0 := ne_of_gt (lt_of_lt_of_le (pow_pos (lt_trans zero_lt_one (exterior_rho_gt_one x)) _) (hp x))
  have hh : exteriorRho x^(2*ell+1) = exteriorRho x^ell*exteriorRho x^(ell+1) := by
    rw [←pow_add]
    congr 1
    omega
  rw [hh]
  field_simp
  <;> ring

end RWZ
