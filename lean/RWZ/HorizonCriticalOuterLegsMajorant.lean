import RWZ.HorizonPeriod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

/-- Angular clearance of the actual horizon disk argument. The estimate is
uniform as h tends to zero; no integral over the removed critical arc occurs. -/
theorem horizon_critical_outer_legs_chord {h t : ℝ}
    (hh1 : h ≤ 1) (ht : t ∈ Icc 0 (2*Real.pi)) :
    (t-Real.pi)^2 ≤ Real.exp 1*Real.pi^2*
      ‖1+circleMap 0 (Real.exp (-h)) t‖^2 := by
  let r := Real.exp (-h)
  have hr : 0 < r := Real.exp_pos _
  have her : 1 ≤ Real.exp 1*r := by
    dsimp [r]
    rw [←Real.exp_add]
    exact Real.one_le_exp_iff.mpr (by linarith)
  have ha : |t-Real.pi| ≤ Real.pi := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hc := Real.cos_le_one_sub_mul_cos_sq ha
  have hcos : Real.cos (t-Real.pi) = -Real.cos t := by simp [Real.cos_sub]
  rw [hcos] at hc
  have hp : 0 < Real.pi^2 := sq_pos_of_pos Real.pi_pos
  have htrig : 2*(t-Real.pi)^2 ≤ Real.pi^2*(1+Real.cos t) := by
    have hm := (div_le_iff₀ hp).mp
      (show 2*(t-Real.pi)^2/Real.pi^2 ≤ 1+Real.cos t by
        have he : 2*(t-Real.pi)^2/Real.pi^2 = 2/Real.pi^2*(t-Real.pi)^2 := by ring
        rw [he]
        linarith only [hc])
    nlinarith only [hm]
  have hd : 2*r*(1+Real.cos t) ≤ 1+2*r*Real.cos t+r^2 := by
    nlinarith only [sq_nonneg (1-r)]
  have he := mul_le_mul_of_nonneg_left hd (Real.exp_pos 1).le
  have hre := mul_le_mul_of_nonneg_right her
    (show 0 ≤ 2*(1+Real.cos t) by linarith [Real.neg_one_le_cos t])
  have hden : 2*(1+Real.cos t) ≤ Real.exp 1*(1+2*r*Real.cos t+r^2) := by
    nlinarith only [he,hre]
  have hm := mul_le_mul_of_nonneg_left hden hp.le
  rw [exterior_circle_norm_formula]
  change (t-Real.pi)^2 ≤ Real.exp 1*Real.pi^2*(1+2*r*Real.cos t+r^2)
  nlinarith only [hm,htrig,sq_nonneg (t-Real.pi)]

theorem horizon_critical_outer_legs_actual_pointwise
    (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) :
    ∃ K : ℝ, 0 < K ∧ ∀ h t : ℝ, 0 < h → h ≤ 1 →
      t ∈ Icc 0 (2*Real.pi) → t ≠ Real.pi →
      ‖horizonPeriodPotential p ell h t‖ ≤ K/(t-Real.pi)^2 := by
  obtain ⟨C,hC,hb⟩ := horizon_period_physical_majorant p ell hell
  refine ⟨C*(Real.exp 1*Real.pi^2),by positivity,?_⟩
  intro h t hh hh1 ht htπ
  have hz : ‖horizonPeriodArgument h t‖ < 1 := by
    rw [horizon_period_argument_norm]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hbound := hb _ hz
  have hd : 0 < ‖1+circleMap 0 (Real.exp (-h)) t‖^2 := by
    have hn : 1-horizonPeriodArgument h t ≠ 0 := by
      intro he
      have he' : horizonPeriodArgument h t=1 := by linear_combination -he
      rw [he',norm_one] at hz
      exact (lt_irrefl _ hz)
    convert sq_pos_of_pos (norm_pos_iff.mpr hn) using 1
    simp only [horizonPeriodArgument,exterior_exp_circle,sub_neg_eq_add]
  have ha : 0 < (t-Real.pi)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr htπ)
  change ‖horizonPeriodPotential p ell h t‖ ≤ _
  have hbound' : ‖horizonPeriodPotential p ell h t‖ ≤
      C/‖1+circleMap 0 (Real.exp (-h)) t‖^2 := by
    simpa only [horizonPeriodPotential,horizonPeriodArgument,
      exterior_exp_circle,sub_neg_eq_add] using hbound
  apply hbound'.trans
  apply (div_le_div_iff₀ hd ha).mpr
  have hc := mul_le_mul_of_nonneg_left (horizon_critical_outer_legs_chord hh1 ht) hC.le
  nlinarith only [hc]

end RWZ
