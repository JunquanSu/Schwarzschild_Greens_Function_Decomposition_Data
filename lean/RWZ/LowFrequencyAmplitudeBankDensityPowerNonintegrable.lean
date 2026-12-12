import RWZ.LowFrequencyAmplitudeBankDensityPowerWindow
import Mathlib.Analysis.SpecialFunctions.Integrals

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

/-- Each isolated actual RIGHT PIA component fails local Bochner L1
on EVERY positive origin interval. No desired power bound is assumed. -/
theorem low_frequency_amplitude_actual_PIA_not_integrable (p : Parity) (ell : ℕ)
    (hell : 2≤ell) (T X Y : ℝ) {b : ℝ} (hb : 0<b) :
    ¬IntegrableOn (fun ν => lowFrequencyAmplitudeOriginPIADensity p ell ν T X Y) (Ioo 0 b) := by
  intro hf
  obtain ⟨ε,a,hε,_hεq,ha,hw⟩ :=
    low_frequency_amplitude_actual_PIA_origin_lower_window p ell hell T X Y
  have hm : 0<min b ε := lt_min hb hε
  have hsub : Ioo (0:ℝ) (min b ε) ⊆ Ioo 0 b :=
    Ioo_subset_Ioo le_rfl (min_le_left _ _)
  have hn := ((hf.mono_set hsub).norm).div_const a
  have hi : IntegrableOn (fun ν : ℝ => ν⁻¹) (Ioo 0 (min b ε)) := by
    apply hn.mono' measurable_inv.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ν hν
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hν.1)]
    apply (le_div_iff₀ ha).mpr
    have hl := (hw ν hν.1 (hν.2.le.trans (min_le_right _ _))).2
    simpa only [div_eq_mul_inv,mul_comm] using hl
  have hi' : IntegrableOn (fun ν : ℝ => ν^(-1:ℝ)) (Ioo 0 (min b ε)) := by
    simpa only [Real.rpow_neg_one] using hi
  have hx := (intervalIntegral.integrableOn_Ioo_rpow_iff hm).mp hi'
  norm_num at hx

theorem low_frequency_amplitude_actual_PIA_reflected_not_integrable (p : Parity) (ell : ℕ)
    (hell : 2≤ell) (T X Y : ℝ) {b : ℝ} (hb : 0<b) :
    ¬IntegrableOn (fun ν => lowFrequencyAmplitudeOriginPIAReflectedDensity p ell hell ν T X Y) (Ioo 0 b) := by
  intro hf
  apply low_frequency_amplitude_actual_PIA_not_integrable p ell hell T X Y hb
  have hn : IntegrableOn (fun ν => -lowFrequencyAmplitudeOriginPIAReflectedDensity p ell hell ν T X Y) (Ioo 0 b) := hf.neg
  apply hn.congr_fun _ measurableSet_Ioo
  intro ν hν
  dsimp only
  rw [low_frequency_amplitude_actual_PIA_reflected_jump p ell hell hν.1 T X Y,neg_neg]

end RWZ
