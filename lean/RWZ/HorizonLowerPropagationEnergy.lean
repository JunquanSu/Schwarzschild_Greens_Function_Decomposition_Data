import RWZ.HorizonLeftReflectionDirectArc
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace RWZ
open Real Complex Set Filter MeasureTheory
open scoped Topology

noncomputable def horizonLowerEnergy (q p : ℂ) : ℝ := Complex.normSq q+Complex.normSq p

noncomputable def horizonLowerEnergyDerivative (s w q p : ℂ) : ℝ :=
  4*s.re*(starRingEnd ℂ q*p).re+2*(starRingEnd ℂ p*(w*q)).re

theorem horizon_lower_energy_nonnegative (q p : ℂ) : 0 ≤ horizonLowerEnergy q p :=
  add_nonneg (Complex.normSq_nonneg q) (Complex.normSq_nonneg p)

theorem horizon_lower_energy_norms (q p : ℂ) :
    horizonLowerEnergy q p = ‖q‖^2+‖p‖^2 := by
  simp only [horizonLowerEnergy,Complex.normSq_eq_norm_sq]

/-- Exact cancellation of the imaginary-frequency free part. This is the
algebraic reason the real-axis growth rate uses |Re(s)|, not |s|^2. -/
theorem horizon_lower_energy_hasDerivAt {q p : ℝ → ℂ} {s w : ℂ} {x : ℝ}
    (hq : HasDerivAt q (s*p x) x) (hp : HasDerivAt p (s*q x+w*q x) x) :
    HasDerivAt (fun t => horizonLowerEnergy (q t) (p t))
      (horizonLowerEnergyDerivative s w (q x) (p x)) x := by
  have hqr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hq
  have hqi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hq
  have hpr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hp
  have hpi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hp
  have hd := ((hqr.mul hqr).add (hqi.mul hqi)).add ((hpr.mul hpr).add (hpi.mul hpi))
  convert hd using 1
  simp [horizonLowerEnergyDerivative,Complex.mul_re,Complex.mul_im]
  ring

theorem horizon_lower_energy_derivative_bound (s w q p : ℂ) :
    |horizonLowerEnergyDerivative s w q p| ≤
      (2*|s.re|+‖w‖)*horizonLowerEnergy q p := by
  have h1 : |(starRingEnd ℂ q*p).re| ≤ ‖q‖*‖p‖ := by
    simpa only [norm_mul,Complex.norm_conj] using Complex.abs_re_le_norm (starRingEnd ℂ q*p)
  have h2 : |(starRingEnd ℂ p*(w*q)).re| ≤ ‖p‖*(‖w‖*‖q‖) := by
    simpa only [norm_mul,Complex.norm_conj] using Complex.abs_re_le_norm (starRingEnd ℂ p*(w*q))
  rw [horizonLowerEnergyDerivative,horizon_lower_energy_norms]
  calc
    _ ≤ |4*s.re*(starRingEnd ℂ q*p).re|+|2*(starRingEnd ℂ p*(w*q)).re| := abs_add_le _ _
    _ = 4 * |s.re| * |(starRingEnd ℂ q*p).re|+2 * |(starRingEnd ℂ p*(w*q)).re| := by
      simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_pos (by norm_num : (0:ℝ)<2)]
    _ ≤ 4 * |s.re| * (‖q‖*‖p‖)+2*(‖p‖*(‖w‖*‖q‖)) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
        (mul_le_mul_of_nonneg_left h2 (by norm_num))
    _ = (2*|s.re|+‖w‖)*(2*‖q‖*‖p‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖q‖-‖p‖)]) (by positivity)

/-- The normalized state is derived from the ordinary classical ODE;
neither normalized equations nor a state estimate are assumptions. -/
theorem horizon_lower_normalized_state_system {V : ℝ → ℝ} {s : ℂ} (hs : s ≠ 0)
    {u v : ℝ → ℂ} (hu : ∀ x, HasDerivAt u (v x) x)
    (hv : ∀ x, HasDerivAt v ((s^2+(V x:ℂ))*u x) x) (x : ℝ) :
    HasDerivAt u (s*(v x/s)) x ∧
      HasDerivAt (fun t => v t/s) (s*u x+((V x:ℂ)/s)*u x) x := by
  constructor
  · convert hu x using 1
    field_simp
  · convert (hv x).div_const s using 1
    field_simp
    ring

end RWZ
