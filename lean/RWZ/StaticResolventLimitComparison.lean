import RWZ.StaticResolventLimitPositive

namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 2000000

/-- A positive-frequency/static ratio is monotone, from its actual W
derivative and ordinary horizon limits. No comparison conclusion is input. -/
theorem static_resolvent_ratio_monotone {P H V : ℝ → ℝ} (s : ℝ)
    (hP : ∀ x, 0 < P x) (hH : ∀ x, 0 < H x)
    (hdP : ∀ x, HasDerivAt P (deriv P x) x)
    (hddP : ∀ x, HasDerivAt (deriv P) (V x*P x) x)
    (hdH : ∀ x, HasDerivAt H (deriv H x) x)
    (hddH : ∀ x, HasDerivAt (deriv H) ((s^2+V x)*H x) x)
    (hPu : Tendsto P atBot (𝓝 1)) (hPdu : Tendsto (deriv P) atBot (𝓝 0))
    (hHu : Tendsto H atBot (𝓝 0)) (hHdu : Tendsto (deriv H) atBot (𝓝 0)) :
    Monotone (fun x => H x/P x) := by
  let W := fun x => P x*deriv H x-H x*deriv P x
  have hdW (x : ℝ) : HasDerivAt W (s^2*P x*H x) x := by
    have h := ((hdP x).mul (hddH x)).sub ((hdH x).mul (hddP x))
    convert h using 1
    ring
  have hWm : Monotone W := monotone_of_deriv_nonneg
    (fun x => (hdW x).differentiableAt) (fun x => by
      rw [(hdW x).deriv]
      exact mul_nonneg (mul_nonneg (sq_nonneg s) (hP x).le) (hH x).le)
  have hWu : Tendsto W atBot (𝓝 0) := by
    simpa only [mul_zero,zero_mul,sub_self] using (hPu.mul hHdu).sub (hHu.mul hPdu)
  have hW : ∀ x, 0 ≤ W x := hWm.le_of_tendsto hWu
  have hdq (x : ℝ) : HasDerivAt (fun y => H y/P y) (W x/P x^2) x := by
    convert (hdH x).div (hdP x) (hP x).ne' using 1
    dsimp [W]
    ring
  apply monotone_of_deriv_nonneg (fun x => (hdq x).differentiableAt)
  intro x
  rw [(hdq x).deriv]
  exact div_nonneg (hW x) (sq_nonneg _)

theorem static_resolvent_comparison {P H : ℝ → ℝ} (hP : ∀ x, 0 < P x)
    (hmono : Monotone (fun x => H x/P x)) (a x : ℝ) (hx : a ≤ x) :
    H a/P a*P x ≤ H x :=
  (le_div_iff₀ (hP x)).mp (hmono hx)

end RWZ
