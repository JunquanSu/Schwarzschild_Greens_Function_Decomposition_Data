import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Quantitative separation from one root off the imaginary axis. No
actual inverse-log, Jost or physical ray is defined in this generic helper. -/
namespace RWZ.PolynomialImaginaryConeBound
open Complex Polynomial

noncomputable def rootScale (z : ℂ) : ℝ :=
  min (1/2) (|z.re|/(4*(1+‖z‖)))

theorem rootScale_pos {z : ℂ} (hz : z.re≠0) : 0<rootScale z := by
  exact lt_min (by norm_num) (div_pos (abs_pos.mpr hz) (by positivity))

theorem rootScale_le_half (z : ℂ) : rootScale z≤1/2 := min_le_left _ _

theorem rootScale_le_real (z : ℂ) : rootScale z≤|z.re|/(4*(1+‖z‖)) := min_le_right _ _

/-- The candidate finite root constant is proved for the ENTIRE relative
imaginary cone, not only a curve or a bounded spatial interval. -/
theorem root_distance {z : ℂ} (hz : z.re≠0) (w : ℂ)
    (hw : |w.re|≤rootScale z*(1+‖w‖)) :
    rootScale z*(1+‖w‖)≤‖w-z‖ := by
  have hc := (rootScale_pos hz).le
  have hden : 0<4*(1+‖z‖) := by positivity
  have hr := (le_div_iff₀ hden).mp (rootScale_le_real z)
  by_cases hlarge : 2*‖z‖+1≤‖w‖
  · have ht : ‖w‖≤‖w-z‖+‖z‖ := by
      calc
        _=‖(w-z)+z‖ := by rw [sub_add_cancel]
        _≤_ := norm_add_le _ _
    have hb := mul_le_mul_of_nonneg_right (rootScale_le_half z)
      (show 0≤1+‖w‖ by positivity)
    linarith
  · have hs : 1+‖w‖≤2*(1+‖z‖) := by linarith [lt_of_not_ge hlarge]
    have hb : rootScale z*(1+‖w‖)≤|z.re|/2 := by
      nlinarith [mul_le_mul_of_nonneg_left hs hc]
    have ht : |z.re|≤|w.re|+‖w-z‖ := by
      calc
        _=|w.re-(w-z).re| := by simp [Complex.sub_re]
        _≤|w.re|+|(w-z).re| := abs_sub _ _
        _≤_ := add_le_add_left (Complex.abs_re_le_norm _) _
    linarith

end RWZ.PolynomialImaginaryConeBound
