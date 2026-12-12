import RWZ.LowFrequencyAmplitudeBankDensityPowerNonintegrable

namespace RWZ
open Set Filter MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_actual_PIA_projection_integral (p : Parity) (ell : ℕ)
    (hell : 2≤ell) (T X Y : ℝ) {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    (∫ ν in a..b, ((-1:ℂ)^ell*lowFrequencyAmplitudeOriginPIADensity p ell ν T X Y).re)=
      ((-1:ℂ)^ell*(∫ ν in a..b, lowFrequencyAmplitudeOriginPIADensity p ell ν T X Y)).re := by
  have hf := (low_frequency_amplitude_actual_PIA_common_cutoff p ell hell T X Y ha hab).1.const_mul ((-1:ℂ)^ell)
  have h := Complex.reCLM.intervalIntegral_comp_comm hf
  simpa only [Complex.reCLM_apply,intervalIntegral.integral_const_mul] using h

/-- Genuine ordinary lower-cutoff divergence of an explicitly signed real
projection of the ACTUAL complex PIA integral, for every fixed upper cutoff. -/
theorem low_frequency_amplitude_actual_PIA_improper_diverges (p : Parity) (ell : ℕ)
    (hell : 2≤ell) (T X Y : ℝ) {b : ℝ} (hb : 0<b) :
    Tendsto (fun a : ℝ => ((-1:ℂ)^ell*
      (∫ ν in a..b, lowFrequencyAmplitudeOriginPIADensity p ell ν T X Y)).re)
      (𝓝[>] 0) atTop := by
  obtain ⟨ε,d,hε,_hεq,hd,hw⟩ :=
    low_frequency_amplitude_actual_PIA_origin_lower_window p ell hell T X Y
  let c := min b ε/2
  have hm : 0<min b ε := lt_min hb hε
  have hc : 0<c := half_pos hm
  have hcb : c≤b := ((half_lt_self hm).trans_le (min_le_left _ _)).le
  have hcε : c≤ε := ((half_lt_self hm).trans_le (min_le_right _ _)).le
  let F : ℝ → ℝ := fun ν => ((-1:ℂ)^ell*lowFrequencyAmplitudeOriginPIADensity p ell ν T X Y).re
  let C : ℝ := ∫ ν in c..b, F ν
  have hcont : ContinuousOn F (Ioi (0:ℝ)) := Complex.continuous_re.comp_continuousOn
    (continuous_const.continuousOn.mul (low_frequency_amplitude_actual_PIA_direct_continuous p ell hell T X Y))
  have hcbInt : IntervalIntegrable F volume c b :=
    (hcont.mono (fun ν hν => hc.trans_le hν.1)).intervalIntegrable_of_Icc hcb
  refine tendsto_atTop.mpr (fun R => ?_)
  have hlog := Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (Real.log c-(R-C)/d)
  filter_upwards [hlog,self_mem_nhdsWithin,
    (eventually_lt_nhds hc).filter_mono nhdsWithin_le_nhds] with a hloga ha hac
  have hacInt : IntervalIntegrable F volume a c :=
    (hcont.mono (fun ν hν => ha.trans_le hν.1)).intervalIntegrable_of_Icc hac.le
  have hlowInt : IntervalIntegrable (fun ν : ℝ => d/ν) volume a c :=
    (continuousOn_const.div continuousOn_id (fun ν hν => (ha.trans_le hν.1).ne')).intervalIntegrable_of_Icc hac.le
  have hcomp := intervalIntegral.integral_mono_on hac.le hlowInt hacInt
    (fun ν hν => (hw ν (ha.trans_le hν.1) (hν.2.trans hcε)).1)
  have hvalue : (∫ ν in a..c, d/ν)=d*(Real.log c-Real.log a) := by
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_const_mul,integral_inv_of_pos ha hc,
      Real.log_div hc.ne' ha.ne']
  rw [hvalue] at hcomp
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hacInt hcbInt
  have hproj := low_frequency_amplitude_actual_PIA_projection_integral p ell hell T X Y ha (hac.le.trans hcb)
  have hR : R≤d*(Real.log c-Real.log a)+C := by
    have hmul := mul_le_mul_of_nonneg_left hloga hd.le
    have hdiv : d*((R-C)/d)=R-C := mul_div_cancel₀ _ hd.ne'
    nlinarith
  calc
    R ≤ d*(Real.log c-Real.log a)+C := hR
    _ ≤ (∫ ν in a..c, F ν)+C := add_le_add_right hcomp C
    _ = ∫ ν in a..b, F ν := hsplit
    _ = _ := hproj

end RWZ
