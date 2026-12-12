import RWZ.NIAHighFrequencyPrimitiveBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Group.Bounded

namespace RWZ.NIAHighFrequency
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology

noncomputable def frequencyCoefficient (c : Channel) (ν : ℝ) : ℝ := coefficient c (2*Real.pi*ν)
noncomputable def absoluteMean (c : Channel) : ℝ := ∫ ν in (0:ℝ)..1, |frequencyCoefficient c ν|
noncomputable def centeredAbsolute (c : Channel) (ν : ℝ) : ℝ :=
  |frequencyCoefficient c ν|-absoluteMean c
noncomputable def centeredPrimitive (c : Channel) (ν : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..ν, centeredAbsolute c u

theorem frequency_coefficient_continuous (c : Channel) : Continuous (frequencyCoefficient c) :=
  (coefficient_continuous c).comp (continuous_const.mul continuous_id)

theorem frequency_coefficient_periodic (c : Channel) : Function.Periodic (frequencyCoefficient c) 1 := by
  intro ν
  unfold frequencyCoefficient
  rw [show 2*Real.pi*(ν+1)=2*Real.pi*ν+2*Real.pi by ring,coefficient_periodic c]

theorem frequency_coefficient_nonzero (c : Channel) {ν : ℝ} (hν : ν ∈ Ioo 0 (1/4:ℝ)) :
    frequencyCoefficient c ν ≠ 0 := by
  have hνp : 0 < ν := hν.1
  have hθ : 0 < 2*Real.pi*ν := by positivity
  have hθp : 2*Real.pi*ν < Real.pi/2 := by nlinarith [Real.pi_pos,hν.2]
  have hs : 0 < Real.sin (2*Real.pi*ν) := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos (2*Real.pi*ν) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hθp⟩
  have hd : Real.pi*modelDenominator (2*Real.pi*ν) ≠ 0 :=
    (mul_pos Real.pi_pos (model_denominator_positive _)).ne'
  cases c
  · exact div_ne_zero hc.ne' hd
  · exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hs.ne') hc.ne') hd
  · exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hs.ne') hc.ne') hd

/-- The mean of |p| is strictly positive although the signed mean is zero.
Positivity is derived for the actual three coefficients, not assumed. -/
theorem absolute_mean_positive (c : Channel) : 0 < absoluteMean c := by
  have hc := (frequency_coefficient_continuous c).abs
  have hpart : 0 < ∫ ν in (0:ℝ)..(1/4), |frequencyCoefficient c ν| :=
    intervalIntegral_pos_of_pos_on (hc.intervalIntegrable 0 (1/4))
      (fun ν hν => abs_pos.mpr (frequency_coefficient_nonzero c hν)) (by norm_num)
  have hrest : 0 ≤ ∫ ν in (1/4:ℝ)..1, |frequencyCoefficient c ν| :=
    intervalIntegral.integral_nonneg (by norm_num) (fun ν _ => abs_nonneg _)
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ:=volume) (0:ℝ) (1/4)) (hc.intervalIntegrable (μ:=volume) (1/4:ℝ) 1)
  unfold absoluteMean
  linarith

theorem centered_absolute_continuous (c : Channel) : Continuous (centeredAbsolute c) :=
  (frequency_coefficient_continuous c).abs.sub continuous_const

theorem centered_absolute_periodic (c : Channel) : Function.Periodic (centeredAbsolute c) 1 := by
  intro ν
  simp only [centeredAbsolute,frequency_coefficient_periodic c ν]

theorem centered_absolute_zero_mean (c : Channel) :
    (∫ ν in (0:ℝ)..1, centeredAbsolute c ν)=0 := by
  change (∫ ν in (0:ℝ)..1, |frequencyCoefficient c ν|-absoluteMean c)=0
  rw [intervalIntegral.integral_sub ((frequency_coefficient_continuous c).abs.intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable 0 1)]
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_mul]
  exact sub_self _

theorem centered_primitive_derivative (c : Channel) (ν : ℝ) :
    HasDerivAt (centeredPrimitive c) (centeredAbsolute c ν) ν := by
  have hc := centered_absolute_continuous c
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 ν)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem centered_primitive_continuous (c : Channel) : Continuous (centeredPrimitive c) :=
  continuous_iff_continuousAt.mpr (fun ν => (centered_primitive_derivative c ν).continuousAt)

theorem centered_primitive_periodic (c : Channel) : Function.Periodic (centeredPrimitive c) 1 := by
  intro ν
  have he := (centered_absolute_periodic c).intervalIntegral_add_eq_add (0:ℝ) ν
    (fun a b => (centered_absolute_continuous c).intervalIntegrable a b)
  simpa only [zero_add,centered_absolute_zero_mean,add_zero] using he

theorem centered_primitive_bound (c : Channel) :
    ∃ C : ℝ, ∀ ν : ℝ, |centeredPrimitive c ν| ≤ C := by
  have hb := (centered_primitive_periodic c).isBounded_of_continuous
    (by norm_num : (1:ℝ) ≠ 0) (centered_primitive_continuous c)
  obtain ⟨C,hC⟩ := hb.exists_norm_le
  exact ⟨C,fun ν => by simpa only [Real.norm_eq_abs] using hC _ ⟨ν,rfl⟩⟩

theorem centered_over_frequency_converges (c : Channel) {a : ℝ} (ha : 0 < a) :
    ∃ l : ℝ, Tendsto (fun B : ℝ => ∫ ν in a..B, centeredAbsolute c ν/ν) atTop (𝓝 l) := by
  obtain ⟨C,hC⟩ := centered_primitive_bound c
  exact RWZ.bounded_primitive_integral_converges ha (centered_primitive_continuous c)
    (centered_absolute_continuous c) (fun ν _ => centered_primitive_derivative c ν) (fun ν _ => hC ν)

end RWZ.NIAHighFrequency
