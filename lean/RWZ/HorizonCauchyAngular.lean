import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace RWZ
open Real Set MeasureTheory
open scoped Topology

/-- Angular distance squared, with no estimate yet. -/
theorem horizon_circle_distance_sq (r t : ℝ) :
    ‖(1 : ℂ) - circleMap 0 r t‖ ^ 2 = (1-r)^2 + 2*r*(1-cos t) := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, circleMap, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, pow_two]
  have h := congrArg (fun x : ℝ => r^2*x) (Real.sin_sq_add_cos_sq t)
  dsimp only at h
  nlinarith [h]

/-- A linear angular lower bound, sufficient for the sharp averaged exponent. -/
theorem horizon_circle_distance_lower {r t : ℝ}
    (hr : 1/2 ≤ r) (hr1 : r < 1) (ht : 0 ≤ t) (htπ : t ≤ π) :
    (1-r+t)/4 ≤ ‖(1:ℂ)-circleMap 0 r t‖ := by
  have hp : 0 < π^2 := sq_pos_of_pos pi_pos
  have hp4 : π^2 ≤ 16 := by nlinarith [pi_le_four, pi_pos]
  have hk : (1/8:ℝ) ≤ 2/π^2 := (le_div_iff₀ hp).mpr (by nlinarith)
  have hc := Real.cos_le_one_sub_mul_cos_sq (show |t| ≤ π by rwa [abs_of_nonneg ht])
  have hc' := mul_le_mul_of_nonneg_right hk (sq_nonneg t)
  have hcos : t^2/8 ≤ 1-cos t := by nlinarith
  have hh := mul_nonneg (show 0 ≤ r-1/2 by linarith) (sub_nonneg.mpr (cos_le_one t))
  have he := horizon_circle_distance_sq r t
  have hn := norm_nonneg ((1:ℂ)-circleMap 0 r t)
  nlinarith [sq_nonneg (1-r-t)]

/-- Circle points remain strictly separated from the singular point. -/
theorem horizon_circle_distance_pos {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    0 < ‖(1:ℂ)-circleMap 0 r t‖ := by
  have hm : ‖circleMap 0 r t‖ = r := by
    simpa only [Metric.mem_sphere, dist_zero_right] using circleMap_mem_sphere (0:ℂ) hr t
  have h := norm_sub_norm_le (1:ℂ) (circleMap 0 r t)
  have h' : 1-r ≤ ‖(1:ℂ)-circleMap 0 r t‖ := by simpa only [norm_one, hm] using h
  linarith

noncomputable def horizonAngularKernel (r t : ℝ) : ℝ :=
  1/(‖(1:ℂ)-circleMap 0 r t‖*sqrt ‖(1:ℂ)-circleMap 0 r t‖)

theorem horizon_circle_distance_gap {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    1-r ≤ ‖(1:ℂ)-circleMap 0 r t‖ := by
  have hm : ‖circleMap 0 r t‖ = r := by
    simpa only [Metric.mem_sphere, dist_zero_right] using circleMap_mem_sphere (0:ℂ) hr t
  simpa only [norm_one, hm] using norm_sub_norm_le (1:ℂ) (circleMap 0 r t)

theorem horizon_angular_kernel_continuous {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    Continuous (horizonAngularKernel r) := by
  have hc : Continuous (fun t : ℝ => ‖(1:ℂ)-circleMap 0 r t‖) := by fun_prop
  exact continuous_const.div (hc.mul hc.sqrt) (fun t =>
    (mul_pos (horizon_circle_distance_pos hr hr1 t)
      (sqrt_pos.mpr (horizon_circle_distance_pos hr hr1 t))).ne')

theorem horizon_angular_kernel_even (r t : ℝ) :
    horizonAngularKernel r (-t) = horizonAngularKernel r t := by
  have hd : ‖(1:ℂ)-circleMap 0 r (-t)‖ = ‖(1:ℂ)-circleMap 0 r t‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [horizon_circle_distance_sq, cos_neg]
  simp only [horizonAngularKernel, hd]

theorem horizon_angular_kernel_periodic (r : ℝ) :
    Function.Periodic (horizonAngularKernel r) (2*π) := by
  intro t
  simp only [horizonAngularKernel, periodic_circleMap (0:ℂ) r t]

noncomputable def horizonShiftKernel (a t : ℝ) : ℝ := 1/((a+t)*sqrt (a+t))

theorem horizon_shift_kernel_continuousOn {a B : ℝ} (ha : 0 < a) :
    ContinuousOn (horizonShiftKernel a) (Icc 0 B) := by
  have hc : ContinuousOn (fun t : ℝ => a+t) (Icc 0 B) :=
    continuousOn_const.add continuousOn_id
  apply continuousOn_const.div (hc.mul hc.sqrt)
  intro t ht
  have hp : 0 < a+t := by linarith [ht.1]
  exact (mul_pos hp (sqrt_pos.mpr hp)).ne'

/-- The explicit primitive supplies the square-root singularity after averaging. -/
theorem horizon_shift_integral_le {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B) :
    (∫ t in (0)..B, horizonShiftKernel a t) ≤ 2/sqrt a := by
  have hc := horizon_shift_kernel_continuousOn (B := B) ha
  have hi : IntervalIntegrable (horizonShiftKernel a) volume 0 B :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hB] using hc)
  have hd (t : ℝ) (ht : t ∈ uIcc 0 B) :
      HasDerivAt (fun t : ℝ => -2/sqrt (a+t)) (horizonShiftKernel a t) t := by
    rw [uIcc_of_le hB] at ht
    have hat : 0 < a+t := by linarith [ht.1]
    have hs := ((hasDerivAt_id t).const_add a).sqrt hat.ne'
    convert (hs.inv (sqrt_pos.mpr hat).ne').const_mul (-2) using 1
    dsimp [horizonShiftKernel]
    have hsq := sq_sqrt hat.le
    field_simp [(sqrt_pos.mpr hat).ne', hat.ne']; nlinarith [hsq]
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [hf]
  simp only [add_zero, neg_div, sub_neg_eq_add]
  linarith [div_nonneg (show (0:ℝ) ≤ 2 by norm_num) (sqrt_nonneg (a+B))]

theorem horizon_angular_kernel_majorant {r t : ℝ}
    (hr : 1/2 ≤ r) (hr1 : r < 1) (ht : 0 ≤ t) (htπ : t ≤ π) :
    horizonAngularKernel r t ≤ 8*horizonShiftKernel (1-r) t := by
  let d := ‖(1:ℂ)-circleMap 0 r t‖
  have hp : 0 < 1-r+t := by linarith
  have hd := horizon_circle_distance_lower hr hr1 ht htπ
  have hs := sqrt_le_sqrt hd
  have he : sqrt ((1-r+t)/4) = sqrt (1-r+t)/2 := by
    rw [sqrt_div hp.le]
    have h4 : sqrt (4:ℝ) = 2 := by
      convert sqrt_sq (show (0:ℝ) ≤ 2 by norm_num) using 1; norm_num
    rw [h4]
  rw [he] at hs
  have hm := mul_le_mul hd hs (by positivity) (norm_nonneg ((1:ℂ)-circleMap 0 r t))
  have hm' : (1-r+t)*sqrt (1-r+t)/8 ≤ d*sqrt d := by
    dsimp [d]
    convert hm using 1; ring
  have hl := one_div_le_one_div_of_le (show 0 < (1-r+t)*sqrt (1-r+t)/8 by positivity) hm'
  dsimp [horizonAngularKernel, horizonShiftKernel]
  convert hl using 1; dsimp [d]; rw [one_div_div]; ring

theorem horizon_angular_integral_symmetric {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    (∫ t in (-π)..π, horizonAngularKernel r t) =
      2*(∫ t in (0:ℝ)..π, horizonAngularKernel r t) := by
  have hc := horizon_angular_kernel_continuous hr hr1
  have he : (∫ t in (-π)..0, horizonAngularKernel r t) =
      ∫ t in (0:ℝ)..π, horizonAngularKernel r t := by
    have h := intervalIntegral.integral_comp_neg (f := horizonAngularKernel r) (a := 0) (b := π)
    have heq : (fun t => horizonAngularKernel r (-t)) = horizonAngularKernel r :=
      funext (horizon_angular_kernel_even r)
    rw [heq] at h
    simpa only [neg_zero] using h.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-π) 0)
    (hc.intervalIntegrable 0 π), he]
  ring

theorem horizon_angular_kernel_small {r : ℝ}
    (hr : 0 ≤ r) (hrhalf : r ≤ 1/2) (t : ℝ) :
    horizonAngularKernel r t ≤ 2/sqrt (1-r) := by
  have ha : 0 < 1-r := by linarith
  have hd := horizon_circle_distance_gap hr t
  have hm := mul_le_mul hd (sqrt_le_sqrt hd) (sqrt_nonneg (1-r))
    (norm_nonneg ((1:ℂ)-circleMap 0 r t))
  have hl := one_div_le_one_div_of_le (mul_pos ha (sqrt_pos.mpr ha)) hm
  have hi : 1/(1-r) ≤ (2:ℝ) := (div_le_iff₀ ha).mpr (by linarith)
  change 1/(‖(1:ℂ)-circleMap 0 r t‖*sqrt ‖(1:ℂ)-circleMap 0 r t‖) ≤ _
  apply hl.trans
  rw [← div_div]
  exact div_le_div_of_nonneg_right hi (sqrt_nonneg (1-r))

/-- Sharp exponent for the actual angular kernel, including r=0. -/
theorem horizon_angular_integral_le {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    (∫ t in (-π)..π, horizonAngularKernel r t) ≤ 32/sqrt (1-r) := by
  have hc := horizon_angular_kernel_continuous hr hr1
  rw [horizon_angular_integral_symmetric hr hr1]
  by_cases hh : r ≤ 1/2
  · have hi : (∫ t in (0:ℝ)..π, horizonAngularKernel r t) ≤ π*(2/sqrt (1-r)) := by
      calc
        _ ≤ ∫ _t in (0:ℝ)..π, 2/sqrt (1-r) :=
          intervalIntegral.integral_mono_on pi_pos.le (hc.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) (fun t _ => horizon_angular_kernel_small hr hh t)
        _ = _ := by simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    calc
      _ ≤ 2*(π*(2/sqrt (1-r))) := mul_le_mul_of_nonneg_left hi (by norm_num)
      _ = (4*π)/sqrt (1-r) := by ring
      _ ≤ 32/sqrt (1-r) := by
        exact div_le_div_of_nonneg_right (by nlinarith [pi_le_four]) (sqrt_nonneg _)
  · have ha : 0 < 1-r := by linarith
    have hg : IntervalIntegrable (horizonShiftKernel (1-r)) volume 0 π :=
      ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le pi_pos.le] using
        (horizon_shift_kernel_continuousOn (B := π) ha))
    have hi : (∫ t in (0:ℝ)..π, horizonAngularKernel r t) ≤ 16/sqrt (1-r) := by
      calc
        _ ≤ ∫ t in (0:ℝ)..π, 8*horizonShiftKernel (1-r) t :=
          intervalIntegral.integral_mono_on pi_pos.le (hc.intervalIntegrable _ _)
            (hg.const_mul 8) (fun t ht => horizon_angular_kernel_majorant (le_of_not_ge hh) hr1 ht.1 ht.2)
        _ = 8*(∫ t in (0:ℝ)..π, horizonShiftKernel (1-r) t) :=
          intervalIntegral.integral_const_mul _ _
        _ ≤ 8*(2/sqrt (1-r)) := mul_le_mul_of_nonneg_left
          (horizon_shift_integral_le ha pi_pos.le) (by norm_num)
        _ = _ := by ring
    calc
      _ ≤ 2*(16/sqrt (1-r)) := mul_le_mul_of_nonneg_left hi (by norm_num)
      _ = _ := by ring

/-- Same averaged integral on the exact parametrization used by Cauchy's formula. -/
theorem horizon_angular_integral_zero_two_pi {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    (∫ t in (0:ℝ)..2*π, horizonAngularKernel r t) ≤ 32/sqrt (1-r) := by
  have hp := (horizon_angular_kernel_periodic r).intervalIntegral_add_eq 0 (-π)
  have he : (∫ t in (0:ℝ)..2*π, horizonAngularKernel r t) =
      ∫ t in (-π)..π, horizonAngularKernel r t := by
    convert hp using 1 <;> ring
  rw [he]
  exact horizon_angular_integral_le hr hr1

end RWZ
