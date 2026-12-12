import RWZ.NIAHighFrequencyStrict

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology

theorem control_positive_parity_signs (θ : ℝ) :
    dominantWave .axial 1 θ=1 ∧ dominantWave .polar 1 θ= -1 := by
  norm_num [dominantWave,RightJost.piaEndpointParityPhase]

theorem control_negative_parity_signs (θ : ℝ) :
    dominantWave .axial (-1) θ= -Real.sin θ ∧
      dominantWave .polar (-1) θ= -Real.sin θ := by
  norm_num [dominantWave]

theorem control_AS_cutoff_saturation : ‖((4:ℝ):ℂ)-(8:ℂ)‖=(8:ℝ)/2 ∧
    ‖((4:ℝ):ℂ)-(4:ℂ)‖<(4:ℝ)/2 := by norm_num

theorem control_actual_second_row_sign :
    ((-(64:ℝ))*(-1)+5*1)/(4-64)= -23/20 ∧
      ((-(64:ℝ))*1+5*1)/(4-64)=59/60 := by norm_num

theorem control_actual_Z_crossed_earlier :
    ∃ a0 : ℝ, 0<a0 ∧ ∀ a : ℝ, a0≤a →
      ¬ ∃ l : ℂ, Tendsto (fun B => ∫ ν in a..B,
        actualTimeDensity .polar 2 (by decide) ν (-3) 2 4) atTop (𝓝 l) :=
  actual_earlier_not_improper .polar 2 (by decide) (by norm_num) (by norm_num)
    (by norm_num [spatialBudget])

theorem control_actual_both_crossed_late (p : Parity) :
    ∃ a : ℝ, 0<a ∧ IntegrableOn
      (fun ν => actualTimeDensity p 2 (by decide) ν (-3) 2 6) (Ioi a) :=
  actual_strict_integral p 2 (by decide) (by norm_num) (by norm_num)
    (by norm_num [spatialBudget])

theorem control_raw_Z_crossed_earlier :
    ∃ a0 : ℝ, 0<a0 ∧ ∀ a : ℝ, a0≤a →
      ¬ ∃ l : ℂ, Tendsto (fun B => ∫ ν in a..B,
        rawTimeDensity .polar 2 (by decide) ν (-3) 2 4) atTop (𝓝 l) :=
  raw_earlier_not_improper .polar 2 (by decide) (by norm_num) (by norm_num)
    (by norm_num [spatialBudget])

theorem control_raw_both_crossed_late (p : Parity) :
    ∃ a : ℝ, 0<a ∧ IntegrableOn
      (fun ν => rawTimeDensity p 2 (by decide) ν (-3) 2 6) (Ioi a) :=
  raw_strict_integral p 2 (by decide) (by norm_num) (by norm_num)
    (by norm_num [spatialBudget])

end RWZ.NIAHighFrequency
