import RWZ.StaticInfinityTail
import RWZ.GreenKernelPhysical

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1500000

noncomputable def staticInfinityField (P : ℝ → ℝ) (K x : ℝ) : ℝ :=
  K*P x*staticInfinityTail P x

noncomputable def staticInfinityFirst (P : ℝ → ℝ) (K x : ℝ) : ℝ :=
  K*(deriv P x*staticInfinityTail P x-(P x)⁻¹)

theorem static_infinity_field_derivative {P : ℝ → ℝ} (hd : ∀ x, DifferentiableAt ℝ P x)
    (hp : ∀ x, exteriorRho x^3 ≤ P x) (K x : ℝ) :
    HasDerivAt (staticInfinityField P K) (staticInfinityFirst P K x) x := by
  have hc : Continuous P := continuous_iff_continuousAt.mpr (fun y => (hd y).continuousAt)
  have hP : P x ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (pow_pos (by have := exterior_rho_gt_one x; linarith) _) (hp x))
  have h := ((hd x).hasDerivAt.const_mul K).mul (static_infinity_tail_derivative hc hp x)
  convert h using 1
  dsimp [staticInfinityFirst]
  field_simp
  <;> ring

theorem static_infinity_field_ode {P V : ℝ → ℝ} (hd : ∀ x, DifferentiableAt ℝ P x)
    (hdd : ∀ x, HasDerivAt (deriv P) (V x*P x) x)
    (hp : ∀ x, exteriorRho x^3 ≤ P x) (K x : ℝ) :
    HasDerivAt (deriv (staticInfinityField P K)) (V x*staticInfinityField P K x) x := by
  have hc : Continuous P := continuous_iff_continuousAt.mpr (fun y => (hd y).continuousAt)
  have hP : P x ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (pow_pos (by have := exterior_rho_gt_one x; linarith) _) (hp x))
  have he : deriv (staticInfinityField P K) = staticInfinityFirst P K :=
    funext (fun y => (static_infinity_field_derivative hd hp K y).deriv)
  rw [he]
  have h := (((hdd x).mul (static_infinity_tail_derivative hc hp x)).sub
    ((hd x).hasDerivAt.inv hP)).const_mul K
  convert h using 1
  dsimp [staticInfinityField]
  field_simp
  <;> ring

theorem static_infinity_wronskian {P : ℝ → ℝ} (hd : ∀ x, DifferentiableAt ℝ P x)
    (hp : ∀ x, exteriorRho x^3 ≤ P x) (K x : ℝ) :
    P x*deriv (staticInfinityField P K) x-staticInfinityField P K x*deriv P x = -K := by
  have hP : P x ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (pow_pos (by have := exterior_rho_gt_one x; linarith) _) (hp x))
  rw [(static_infinity_field_derivative hd hp K x).deriv]
  dsimp [staticInfinityFirst,staticInfinityField]
  field_simp
  <;> ring

end RWZ
