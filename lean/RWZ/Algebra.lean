import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Exact algebra only. No RWZ analytic or physical estimates are assumed. -/
namespace RWZ
open Real

theorem distance_le_radial_sum (X Y : ℝ) : |X - Y| ≤ |X| + |Y| := by
  simpa [sub_eq_add_neg] using abs_add_le X (-Y)

theorem sum_le_radial_sum (X Y : ℝ) : X + Y ≤ |X| + |Y| :=
  add_le_add (le_abs_self X) (le_abs_self Y)

theorem neg_sum_le_radial_sum (X Y : ℝ) : -(X + Y) ≤ |X| + |Y| := by
  linarith [neg_le_abs X, neg_le_abs Y]

theorem crossed_distance (X Y : ℝ) (hX : 0 ≤ X) (hY : Y ≤ 0) :
    |X-Y| = |X| + |Y| := by
  rw [abs_of_nonneg hX, abs_of_nonpos hY, abs_of_nonneg (by linarith : 0 ≤ X-Y)]
  ring

theorem same_side_window (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) :
    |X-Y| < |X| + |Y| := by
  rw [abs_of_pos hX, abs_of_pos hY, abs_lt]
  constructor <;> linarith

/-- The full jump numerator identity, with Wronskian W[f,g]=f g'-g f'. -/
def wronskian (f df g dg : ℂ) : ℂ := f*dg-g*df

theorem wronskian_jump (H dH U dU D dD : ℂ) :
    D * wronskian H dH U dU - U * wronskian H dH D dD =
      H * wronskian D dD U dU := by
  unfold wronskian
  ring

/-- Leading NIA denominator separation. This does not establish uniform N1. -/
theorem nia_denominator (θ : ℝ) : 1 ≤ 1 + 3 * cos θ ^ 2 := by
  nlinarith [sq_nonneg (cos θ)]

theorem nia_leading_modulus_sq (θ : ℝ) :
    sin θ ^ 2 + (2*cos θ)^2 = 1 + 3*cos θ^2 := by
  nlinarith [sin_sq_add_cos_sq θ]

/-- A small complex remainder preserves separation once a leading bound is known. -/
theorem denominator_stability (z e : ℂ) (hz : 1 ≤ ‖z‖) (he : ‖e‖ ≤ 1/2) :
    1/2 ≤ ‖z+e‖ := by
  have h := norm_add_le (z+e) (-e)
  simp only [add_neg_cancel_right, norm_neg] at h
  linarith

/-- The epsilon spatial offset in the PIA strict convergence proof can be fixed. -/
theorem pia_positive_margin (S T : ℝ) (h : T < S) :
    ∃ a : ℝ, 0 < a ∧ 0 < S-T-2*a := by
  refine ⟨(S-T)/4, by linarith, by linarith⟩

/-- No leading inverse estimate follows from the exact scattering identity alone. -/
theorem scattering_identity_does_not_exclude_zero :
    ∃ a aMinus bR bL : ℂ, a*aMinus+bR*bL=1 ∧ a=0 ∧ aMinus=1 := by
  exact ⟨0,1,1,1,by norm_num, rfl, rfl⟩
end RWZ
