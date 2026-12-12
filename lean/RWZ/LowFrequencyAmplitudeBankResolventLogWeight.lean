import RWZ.LowFrequencyAmplitudeVerticalWeight
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

noncomputable def lowFrequencyAmplitudeResolventLogWeight (X : ℝ) : ℝ :=
  1+Real.log (1+|X|)

theorem low_frequency_amplitude_resolvent_log_weight_one (X : ℝ) :
    1≤lowFrequencyAmplitudeResolventLogWeight X := by
  have h := Real.log_nonneg (show 1≤1+|X| by linarith [abs_nonneg X])
  dsimp [lowFrequencyAmplitudeResolventLogWeight]
  linarith

theorem low_frequency_amplitude_resolvent_log_weight_continuous :
    Continuous lowFrequencyAmplitudeResolventLogWeight :=
  continuous_const.add ((continuous_const.add continuous_abs).log
    (fun X : ℝ => ne_of_gt (by positivity : 0<1+|X|)))

theorem low_frequency_amplitude_resolvent_log_majorant {C : ℝ} (hC : 0<C) (u : ℝ) :
    ‖lowFrequencyAmplitudeVerticalWeight C u‖*lowFrequencyAmplitudeResolventLogWeight u≤
      (6*C)*(1+|u|)^(-(3/2:ℝ)) := by
  let x := 1+|u|
  have hx : 0<x := by dsimp [x]; positivity
  have hx1 : 1≤x := by dsimp [x]; linarith [abs_nonneg u]
  have hhalf : 1≤x^(1/2:ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hl := Real.log_le_rpow_div hx.le (by norm_num : (0:ℝ)<1/2)
  have hH : lowFrequencyAmplitudeResolventLogWeight u≤3*x^(1/2:ℝ) := by
    dsimp [lowFrequencyAmplitudeResolventLogWeight]
    change 1+Real.log x≤_
    linarith
  have hd : 0<1+u^2 := by positivity
  have hx2 : x^2≤2*(1+u^2) := by
    dsimp [x]
    nlinarith [sq_abs u,sq_nonneg (|u|-1)]
  have hfrac : C/(1+u^2)≤2*C/x^2 :=
    (div_le_div_iff₀ hd (pow_pos hx 2)).mpr (by nlinarith)
  have hw : ‖lowFrequencyAmplitudeVerticalWeight C u‖=C/(1+u^2) := by
    simp only [lowFrequencyAmplitudeVerticalWeight,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hC hd)]
  rw [hw]
  calc
    _ ≤ (2*C/x^2)*(3*x^(1/2:ℝ)) := mul_le_mul hfrac hH
      (show 0≤lowFrequencyAmplitudeResolventLogWeight u from (by linarith [low_frequency_amplitude_resolvent_log_weight_one u]))
      (by positivity)
    _ = (6*C)*(x^(1/2:ℝ)/x^2) := by ring
    _ = _ := by
      congr 1
      rw [←Real.rpow_natCast,←Real.rpow_sub hx]
      norm_num [x]

/-- The ACTUAL common ordered weight has a genuine logarithmic moment.
This is a derived integrability result, not a weighted forcing premise. -/
theorem low_frequency_amplitude_resolvent_log_moment {C : ℝ} (hC : 0<C) :
    Integrable (fun u : ℝ => ‖lowFrequencyAmplitudeVerticalWeight C u‖*
      lowFrequencyAmplitudeResolventLogWeight u) := by
  have hm : Integrable (fun u : ℝ => (1+‖u‖)^(-(3/2:ℝ))) :=
    integrable_one_add_norm (by norm_num : (Module.finrank ℝ ℝ:ℝ)<3/2)
  have hc := (low_frequency_amplitude_vertical_weight_continuous C).norm.mul
    low_frequency_amplitude_resolvent_log_weight_continuous
  apply (hm.const_mul (6*C)).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun u => by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (by
      linarith [low_frequency_amplitude_resolvent_log_weight_one u]))]
    simpa only [Real.norm_eq_abs] using low_frequency_amplitude_resolvent_log_majorant hC u)

end RWZ
