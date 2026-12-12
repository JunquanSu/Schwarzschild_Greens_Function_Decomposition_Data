import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

namespace RWZ
open Real Set MeasureTheory intervalIntegral

/-- Linear lower chord on the left half of the semicircle. -/
theorem sine_chord_left (θ : ℝ) (h0 : 0 ≤ θ) (hπ : θ ≤ π/2) :
    (2/π)*θ ≤ sin θ := Real.mul_le_sin h0 hπ

/-- Linear lower chord on the right half, so real endcaps are included. -/
theorem sine_chord_right (θ : ℝ) (h0 : π/2 ≤ θ) (hπ : θ ≤ π) :
    (2/π)*(π-θ) ≤ sin θ := by
  have h := Real.mul_le_sin (x := π-θ) (by linarith) (by linarith)
  simpa only [Real.sin_pi_sub] using h

/-- Elementary exponential primitive, used without a physical envelope hypothesis. -/
theorem integral_exp_linear (c u v : ℝ) (hc : c ≠ 0) :
    (∫ θ in u..v, exp (c*θ)) = (exp (c*v)-exp (c*u))/c := by
  have h := intervalIntegral.integral_comp_mul_left (f := fun θ : ℝ => exp θ)
    (a := u) (b := v) hc
  rw [integral_exp] at h
  simpa [div_eq_mul_inv, mul_comm] using h

/-- Exact finite-radius Jordan estimate, sharper than pi/a. -/
theorem jordan_bound_sharp (a : ℝ) (ha : 0 < a) :
    (∫ θ in (0:ℝ)..π, exp (-a*sin θ)) ≤ π*(1-exp (-a))/a := by
  let f : ℝ → ℝ := fun θ => exp (-a*sin θ)
  have hf : Continuous f := by fun_prop
  have hs : (∫ θ in (π/2)..π, f θ) = ∫ θ in (0:ℝ)..(π/2), f θ := by
    have hh := intervalIntegral.integral_comp_sub_left (f := f) (a := π/2) (b := π) π
    have he : (fun θ => f (π-θ)) = f := by
      funext θ
      simp [f, sin_pi_sub]
    rw [he] at hh
    simpa only [sub_self, show π-π/2 = π/2 by ring] using hh
  have hsplit : (∫ θ in (0:ℝ)..π, f θ) = 2 * ∫ θ in (0:ℝ)..(π/2), f θ := by
    rw [← integral_add_adjacent_intervals (hf.intervalIntegrable 0 (π/2))
      (hf.intervalIntegrable (π/2) π), hs]
    ring
  have hm : (∫ θ in (0:ℝ)..(π/2), f θ) ≤ ∫ θ in (0:ℝ)..(π/2), exp ((-a*(2/π))*θ) := by
    apply integral_mono_on (by positivity) (hf.intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro θ hθ
    apply exp_le_exp.mpr
    dsimp [f]
    have := mul_le_mul_of_nonpos_left (sine_chord_left θ hθ.1 hθ.2) (by linarith : -a ≤ 0)
    nlinarith
  have hc : -a*(2/π) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ha.ne') (div_ne_zero two_ne_zero pi_ne_zero)
  rw [integral_exp_linear _ _ _ hc] at hm
  have he : (-a*(2/π))*(π/2) = -a := by field_simp; ring
  rw [he] at hm
  simp only [mul_zero, exp_zero] at hm
  change (∫ θ in (0:ℝ)..π, f θ) ≤ _
  rw [hsplit]
  calc
    2*(∫ θ in (0:ℝ)..(π/2), f θ) ≤ 2*((exp (-a)-1)/(-a*(2/π))) := by linarith
    _ = π*(1-exp (-a))/a := by field_simp; ring

theorem jordan_bound (a : ℝ) (ha : 0 < a) :
    (∫ θ in (0:ℝ)..π, exp (-a*sin θ)) ≤ π/a := by
  apply (jordan_bound_sharp a ha).trans
  apply (div_le_div_iff_of_pos_right ha).mpr
  nlinarith [exp_pos (-a), pi_pos]

/-- At zero damping the integral is pi, so strictness is essential. -/
theorem zero_gap_counterexample :
    (∫ θ : ℝ in (0:ℝ)..π, exp (-(0:ℝ)*sin θ)) = π ∧ 0 < π := by
  simp [pi_pos]
end RWZ
