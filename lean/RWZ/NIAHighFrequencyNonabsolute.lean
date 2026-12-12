import RWZ.NIAHighFrequencyAbsoluteMean
import Mathlib.Analysis.SpecialFunctions.Integrals

namespace RWZ.NIAHighFrequency
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology

theorem absolute_integral_decomposition (c : Channel) {a B : ℝ} (ha : 0 < a) (hB : a ≤ B) :
    (∫ ν in a..B, |frequencyCoefficient c ν|/ν) =
      (∫ ν in a..B, centeredAbsolute c ν/ν)+absoluteMean c*(Real.log B-Real.log a) := by
  have hBp : 0 < B := ha.trans_le hB
  have hn (ν : ℝ) (hν : ν ∈ uIcc a B) : ν ≠ 0 := by
    rw [uIcc_of_le hB] at hν
    exact (ha.trans_le hν.1).ne'
  have hc : IntervalIntegrable (fun ν => centeredAbsolute c ν/ν) volume a B :=
    ((centered_absolute_continuous c).continuousOn.div continuousOn_id hn).intervalIntegrable
  have hi : IntervalIntegrable (fun ν : ℝ => 1/ν) volume a B :=
    (continuousOn_const.div continuousOn_id hn).intervalIntegrable
  have he : (fun ν => |frequencyCoefficient c ν|/ν) =
      (fun ν => centeredAbsolute c ν/ν+absoluteMean c*(1/ν)) := by
    funext ν
    unfold centeredAbsolute
    ring
  rw [he,intervalIntegral.integral_add hc (hi.const_mul _),intervalIntegral.integral_const_mul,
    integral_one_div_of_pos ha hBp,Real.log_div hBp.ne' ha.ne']

/-- Zero signed mean gives ordinary convergence; the positive absolute
period mean forces a logarithmic divergence. No absolute-mean premise. -/
theorem absolute_integral_not_converges (c : Channel) {a : ℝ} (ha : 0 < a) :
    ¬ ∃ l : ℝ, Tendsto (fun B : ℝ => ∫ ν in a..B, |frequencyCoefficient c ν|/ν) atTop (𝓝 l) := by
  rintro ⟨l,hl⟩
  obtain ⟨k,hk⟩ := centered_over_frequency_converges c ha
  have hmean := absolute_mean_positive c
  have hm : Tendsto (fun B : ℝ => absoluteMean c*(Real.log B-Real.log a)) atTop (𝓝 (l-k)) := by
    apply (hl.sub hk).congr'
    filter_upwards [eventually_ge_atTop a] with B hB
    rw [absolute_integral_decomposition c ha hB]
    ring
  have hlog : Tendsto Real.log atTop (𝓝 ((l-k)/absoluteMean c+Real.log a)) := by
    apply ((hm.div_const (absoluteMean c)).add_const (Real.log a)).congr'
    filter_upwards [] with B
    field_simp [hmean.ne']
  exact (not_tendsto_nhds_of_tendsto_atTop Real.tendsto_log_atTop _) hlog

theorem coefficient_over_frequency_not_integrable (c : Channel) {a : ℝ} (ha : 0 < a) :
    ¬ IntegrableOn (fun ν => frequencyCoefficient c ν/ν) (Ioi a) := by
  intro hi
  have hg : IntegrableOn (fun ν => |frequencyCoefficient c ν|/ν) (Ioi a) := by
    apply hi.norm.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ν hν
    have hp : 0 < ν := ha.trans hν
    simp only [Real.norm_eq_abs,abs_div,abs_of_pos hp]
  have hl := intervalIntegral_tendsto_integral_Ioi a hg tendsto_id
  exact absolute_integral_not_converges c ha ⟨_,hl⟩

end RWZ.NIAHighFrequency
