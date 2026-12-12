import RWZ.BesselMatchLocal
import RWZ.BesselMatchWeights

/-! Actual ordered weighted comparison kernel. All column estimates are
instantiated from the actual frozen normalized I/K basis. -/
namespace RWZ
open Complex Filter Set
open scoped Topology

noncomputable def besselMatchColumnConstant : ℝ :=
  besselMatchLocalConstant + 1 +
    ‖2 * besselSecondUnitConstant‖ * besselBoundsStripConstant false 0 +
    ‖besselSecondUnitConstant⁻¹‖ * besselBoundsStripConstant true 0

theorem bessel_match_column_constant_bounds :
    besselMatchLocalConstant ≤ besselMatchColumnConstant ∧
    ‖2 * besselSecondUnitConstant‖ * besselBoundsStripConstant false 0 ≤ besselMatchColumnConstant ∧
    ‖besselSecondUnitConstant⁻¹‖ * besselBoundsStripConstant true 0 ≤ besselMatchColumnConstant ∧
    0 ≤ besselMatchColumnConstant := by
  have hB := bessel_match_local_constant_bounds.1
  have hP : 0 ≤ ‖2 * besselSecondUnitConstant‖ * besselBoundsStripConstant false 0 := by
    unfold besselBoundsStripConstant; positivity
  have hU : 0 ≤ ‖besselSecondUnitConstant⁻¹‖ * besselBoundsStripConstant true 0 := by
    unfold besselBoundsStripConstant; positivity
  unfold besselMatchColumnConstant
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem bessel_match_ray_slit (upper : Bool) {t : ℝ} (ht : 0 < t) :
    besselBoundsDirection upper * (t : ℂ) ∈ Complex.slitPlane := by
  cases upper <;> simp [besselBoundsDirection, Complex.mem_slitPlane_iff, ht.ne']

theorem bessel_match_ray_norm (upper : Bool) {t : ℝ} (ht : 0 < t) :
    ‖besselBoundsDirection upper * (t : ℂ)‖ = t := by
  rw [norm_mul, bessel_bounds_direction_norm, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos ht]

/-- Both actual rows with their regular/singular comparison weights. -/
theorem bessel_match_actual_ray_columns (upper : Bool) {t : ℝ} (ht : 0 < t) :
    ‖besselMatchColumn false (besselBoundsDirection upper * (t : ℂ))‖ ≤
      besselMatchColumnConstant * besselMatchWeight false t ∧
    ‖deriv (besselMatchColumn false) (besselBoundsDirection upper * (t : ℂ))‖ ≤
      besselMatchColumnConstant * besselMatchWeight true t ∧
    ‖besselMatchColumn true (besselBoundsDirection upper * (t : ℂ))‖ ≤
      besselMatchColumnConstant * besselMatchDualWeight false t ∧
    ‖deriv (besselMatchColumn true) (besselBoundsDirection upper * (t : ℂ))‖ ≤
      besselMatchColumnConstant * besselMatchDualWeight true t := by
  have hs := Real.sqrt_pos.2 ht
  have hn := bessel_match_ray_norm upper ht
  have hD := bessel_match_column_constant_bounds
  by_cases ht1 : t ≤ 1
  · have h := bessel_match_actual_local_rows (bessel_match_ray_slit upper ht) (by rw [hn]; exact ht1)
    rw [hn] at h
    simp only [besselMatchWeight, besselMatchDualWeight, if_pos ht1, Bool.false_eq_true, if_false, if_true]
    constructor
    · exact h.1.trans (mul_le_mul_of_nonneg_right hD.1 (by positivity))
    constructor
    · exact h.2.1.trans (mul_le_mul_of_nonneg_right hD.1 hs.le)
    constructor
    · rw [mul_one_div]
      apply (le_div_iff₀ hs).2
      nlinarith only [h.2.2.1, hD.1]
    · rw [mul_one_div]
      apply (le_div_iff₀ (mul_pos ht hs)).2
      nlinarith only [h.2.2.2, hD.1]
  · have hy : 1 ≤ |(besselBoundsDirection upper * (t : ℂ)).im| := by
      cases upper <;> simp [besselBoundsDirection, abs_of_pos ht] <;> linarith
    have hx : |(besselBoundsDirection upper * (t : ℂ)).re| ≤ (0 : ℝ) := by
      cases upper <;> simp [besselBoundsDirection]
    have hP := bessel_bounds_scaled_regular_strip hy hx
    have hU := bessel_bounds_unit_recessive_strip hy hx
    simp only [besselMatchWeight, besselMatchDualWeight, if_neg ht1, mul_one]
    exact ⟨hP.1.trans hD.2.1, hP.2.trans hD.2.1, hU.1.trans hD.2.2.1, hU.2.trans hD.2.2.1⟩

noncomputable def besselMatchKernelRow (first : Bool) (z w : ℂ) : ℂ :=
  if first then besselMatchKernelFirst z w else besselMatchKernel z w

/-- Actual kernel estimate before source and perturbation weights are applied. -/
theorem bessel_match_actual_ray_kernel_rows (first upper : Bool) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) :
    ‖besselMatchKernelRow first (besselBoundsDirection upper * (s : ℂ))
      (besselBoundsDirection upper * (t : ℂ))‖ ≤ (besselMatchColumnConstant ^ 2 / 2) *
      (besselMatchWeight first s * besselMatchDualWeight false t +
        besselMatchDualWeight first s * besselMatchWeight false t) := by
  have hS := bessel_match_actual_ray_columns upper hs
  have hT := bessel_match_actual_ray_columns upper ht
  have hD := bessel_match_column_constant_bounds.2.2.2
  have hbound {a b c d : ℂ}
      (ha : ‖a‖ ≤ besselMatchColumnConstant * besselMatchWeight first s)
      (hb : ‖b‖ ≤ besselMatchColumnConstant * besselMatchDualWeight false t)
      (hc : ‖c‖ ≤ besselMatchColumnConstant * besselMatchDualWeight first s)
      (hd : ‖d‖ ≤ besselMatchColumnConstant * besselMatchWeight false t) :
      ‖(a * b - c * d) / (2 : ℂ)‖ ≤ (besselMatchColumnConstant ^ 2 / 2) *
        (besselMatchWeight first s * besselMatchDualWeight false t +
          besselMatchDualWeight first s * besselMatchWeight false t) := by
    have h := norm_sub_le (a * b) (c * d)
    rw [norm_mul, norm_mul] at h
    have h1 := mul_le_mul ha hb (norm_nonneg _) (mul_nonneg hD (bessel_match_weight_pos first hs).le)
    have h2 := mul_le_mul hc hd (norm_nonneg _) (mul_nonneg hD (bessel_match_dual_weight_pos first hs).le)
    rw [norm_div]
    norm_num only [norm_ofNat]
    nlinarith only [h, h1, h2]
  cases first
  · exact hbound hS.1 hT.2.2.1 hS.2.2.1 hT.1
  · exact hbound hS.2.1 hT.2.2.1 hS.2.2.2 hT.1

/-- The integrable t^-1/2/t^-3/2 weight is a consequence of the actual kernel. -/
theorem bessel_match_actual_weighted_kernel (first upper : Bool) {s t : ℝ}
    (ht : 0 < t) (hts : t ≤ s) :
    ‖besselMatchKernelRow first (besselBoundsDirection upper * (s : ℂ))
      (besselBoundsDirection upper * (t : ℂ))‖ *
        (besselMatchWeight false t / (t * Real.sqrt t)) ≤
      besselMatchColumnConstant ^ 2 * besselMatchWeight first s * besselMatchMajorant t := by
  have h := bessel_match_actual_ray_kernel_rows first upper (lt_of_lt_of_le ht hts) ht
  have hp : 0 ≤ besselMatchWeight false t / (t * Real.sqrt t) :=
    div_nonneg (bessel_match_weight_pos false ht).le (by positivity)
  calc
    _ ≤ ((besselMatchColumnConstant ^ 2 / 2) *
        (besselMatchWeight first s * besselMatchDualWeight false t +
          besselMatchDualWeight first s * besselMatchWeight false t)) *
            (besselMatchWeight false t / (t * Real.sqrt t)) := mul_le_mul_of_nonneg_right h hp
    _ = (besselMatchColumnConstant ^ 2 / 2) *
        ((besselMatchWeight first s * besselMatchDualWeight false t +
          besselMatchDualWeight first s * besselMatchWeight false t) *
            (besselMatchWeight false t / (t * Real.sqrt t))) := by ring
    _ ≤ (besselMatchColumnConstant ^ 2 / 2) *
        (2 * besselMatchWeight first s * besselMatchMajorant t) :=
      mul_le_mul_of_nonneg_left (bessel_match_weighted_product_bound first ht hts) (by positivity)
    _ = _ := by ring

/-- Pointwise actual perturbation-action estimate, ready for integration. -/
theorem bessel_match_actual_perturbation_integrand (first upper : Bool) {s t ε Y : ℝ}
    (ht : 0 < t) (hts : t ≤ s) (hε : 0 ≤ ε) (hY : 0 ≤ Y) {q f : ℂ}
    (hq : ‖q‖ ≤ ε / (t * Real.sqrt t)) (hf : ‖f‖ ≤ Y * besselMatchWeight false t) :
    ‖besselMatchKernelRow first (besselBoundsDirection upper * (s : ℂ))
      (besselBoundsDirection upper * (t : ℂ)) * q * f‖ ≤
      (ε * Y * besselMatchColumnConstant ^ 2 * besselMatchWeight first s) * besselMatchMajorant t := by
  have hprod := mul_le_mul hq hf (norm_nonneg f) (div_nonneg hε (by positivity))
  have h := mul_le_mul_of_nonneg_left hprod
    (norm_nonneg (besselMatchKernelRow first (besselBoundsDirection upper * (s : ℂ))
      (besselBoundsDirection upper * (t : ℂ))))
  have hK := mul_le_mul_of_nonneg_left (bessel_match_actual_weighted_kernel first upper ht hts) (mul_nonneg hε hY)
  rw [norm_mul, norm_mul]
  simp only [div_eq_mul_inv] at h hK
  nlinarith only [h, hK]

end RWZ
