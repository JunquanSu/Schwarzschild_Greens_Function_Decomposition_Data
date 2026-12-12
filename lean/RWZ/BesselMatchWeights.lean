import RWZ.BesselMatchAmplitude
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! Explicit comparison weights. Their arithmetic is checked separately
from the actual Bessel instantiation; they are not assumptions on a kernel. -/
namespace RWZ
open Set MeasureTheory
open scoped Topology

noncomputable def besselMatchWeight (first : Bool) (t : ℝ) : ℝ :=
  if t ≤ 1 then (if first then Real.sqrt t else t * Real.sqrt t) else 1

noncomputable def besselMatchDualWeight (first : Bool) (t : ℝ) : ℝ :=
  if t ≤ 1 then (if first then 1 / (t * Real.sqrt t) else 1 / Real.sqrt t) else 1

noncomputable def besselMatchMajorant (t : ℝ) : ℝ :=
  if t ≤ 1 then 1 / Real.sqrt t else 1 / (t * Real.sqrt t)

theorem bessel_match_weight_pos (b : Bool) {t : ℝ} (ht : 0 < t) : 0 < besselMatchWeight b t := by
  unfold besselMatchWeight
  split_ifs <;> positivity

theorem bessel_match_dual_weight_pos (b : Bool) {t : ℝ} (ht : 0 < t) : 0 < besselMatchDualWeight b t := by
  unfold besselMatchDualWeight
  split_ifs <;> positivity

theorem bessel_match_majorant_pos {t : ℝ} (ht : 0 < t) : 0 < besselMatchMajorant t := by
  unfold besselMatchMajorant
  split_ifs <;> positivity

/-- The weighted regular/singular cross term is ordered in the Volterra direction. -/
theorem bessel_match_weight_cross (b : Bool) {s t : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    besselMatchDualWeight b s * besselMatchWeight false t ≤
      besselMatchWeight b s * besselMatchDualWeight false t := by
  have hs : 0 < s := lt_of_lt_of_le ht hts
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hs2 := Real.sq_sqrt hs.le
  have ht2 := Real.sq_sqrt ht.le
  have heq (x : ℝ) (hx : 0 ≤ x) : (x * Real.sqrt x) * Real.sqrt x = x ^ 2 := by
    calc
      _ = x * (Real.sqrt x ^ 2) := by ring
      _ = _ := by rw [Real.sq_sqrt hx]; ring
  by_cases ht1 : t ≤ 1
  · by_cases hs1 : s ≤ 1
    · have hprod : (t * Real.sqrt t) * Real.sqrt t ≤ (s * Real.sqrt s) * Real.sqrt s := by
        rw [heq t ht.le, heq s hs.le]
        nlinarith only [ht, hs, hts]
      cases b
      · have h : (t * Real.sqrt t) / Real.sqrt s ≤ (s * Real.sqrt s) / Real.sqrt t :=
          (div_le_div_iff₀ hss hst).2 hprod
        simpa only [besselMatchDualWeight, besselMatchWeight, if_pos ht1, if_pos hs1,
          Bool.false_eq_true, if_false, div_eq_mul_inv, one_mul, mul_comm, mul_left_comm, mul_assoc] using h
      · have h : (t * Real.sqrt t) / (s * Real.sqrt s) ≤ Real.sqrt s / Real.sqrt t :=
          (div_le_div_iff₀ (mul_pos hs hss) hst).2 (by nlinarith only [hprod])
        simpa only [besselMatchDualWeight, besselMatchWeight, if_pos ht1, if_pos hs1,
          if_true, Bool.false_eq_true, if_false, div_eq_mul_inv, one_mul, mul_comm, mul_left_comm, mul_assoc] using h
    · have h : t * Real.sqrt t ≤ 1 / Real.sqrt t := by
        apply (le_div_iff₀ hst).2
        rw [heq t ht.le]
        nlinarith only [ht, ht1]
      simpa only [besselMatchDualWeight, besselMatchWeight, if_pos ht1, if_neg hs1,
        Bool.false_eq_true, if_false, one_mul, mul_one] using h
  · have hs1 : ¬ s ≤ 1 := by linarith
    simp [besselMatchDualWeight, besselMatchWeight, ht1, hs1]

theorem bessel_match_majorant_identity {t : ℝ} (ht : 0 < t) :
    besselMatchDualWeight false t * (besselMatchWeight false t / (t * Real.sqrt t)) =
      besselMatchMajorant t := by
  by_cases ht1 : t ≤ 1
  · simp [besselMatchDualWeight, besselMatchWeight, besselMatchMajorant, ht1,
      ht.ne', (Real.sqrt_pos.2 ht).ne']
  · simp [besselMatchDualWeight, besselMatchWeight, besselMatchMajorant, ht1]

theorem bessel_match_weighted_product_bound (b : Bool) {s t : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    (besselMatchWeight b s * besselMatchDualWeight false t +
      besselMatchDualWeight b s * besselMatchWeight false t) *
        (besselMatchWeight false t / (t * Real.sqrt t)) ≤
      2 * besselMatchWeight b s * besselMatchMajorant t := by
  have h := bessel_match_weight_cross b ht hts
  have hp : 0 ≤ besselMatchWeight false t / (t * Real.sqrt t) := by
    exact div_nonneg (bessel_match_weight_pos false ht).le (by positivity)
  calc
    _ ≤ (2 * besselMatchWeight b s * besselMatchDualWeight false t) *
        (besselMatchWeight false t / (t * Real.sqrt t)) :=
      mul_le_mul_of_nonneg_right (by linarith only [h]) hp
    _ = _ := by rw [mul_assoc, bessel_match_majorant_identity ht]

end RWZ
