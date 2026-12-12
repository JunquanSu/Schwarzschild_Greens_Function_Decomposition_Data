import RWZ.SphericalSheetSeparationGeometry

namespace RWZ
open Set Filter Complex
open scoped Topology

/-- Automatic lower logarithmic distance from the horizon on the SAME
actual inverse sheet. No fitted cutoff, root gap or branch choice premise. -/
theorem low_frequency_amplitude_angular_log_lower (A : ℝ) {Z : ℂ}
    (hZ : Z ∈ exteriorAnalyticDomain) (hZA : Z.re=A) :
    min 0 (A-2) ≤ Real.log ‖exteriorAnalyticRho Z-1‖ := by
  let r := exteriorAnalyticRho Z
  have hi := exterior_analytic_inverse Z hZ
  have hr : r-1 ≠ 0 := Complex.slitPlane_ne_zero hi.1
  have he : r.re+Real.log ‖r-1‖=A := by
    simpa only [exterior_tortoise_re,hZA] using congrArg Complex.re hi.2
  by_cases hsmall : ‖r-1‖ ≤ 1
  · have hn : ‖r‖ ≤ 2 := by
      have h := norm_add_le (r-1) (1:ℂ)
      simp only [sub_add_cancel,norm_one] at h
      linarith
    have hre := (Complex.re_le_norm r).trans hn
    exact (min_le_right 0 (A-2)).trans (by linarith)
  · have hlog := Real.log_nonneg (le_of_lt (lt_of_not_ge hsmall))
    exact (min_le_left 0 (A-2)).trans hlog

noncomputable def lowFrequencyAmplitudeAngularEta (A ν : ℝ) : ℝ :=
  ν*(1+|A|+|min 0 (A-2)|)+|ν*Real.log ν|

theorem low_frequency_amplitude_angular_eta_nonneg (A : ℝ) {ν : ℝ} (hν : 0 ≤ ν) :
    0 ≤ lowFrequencyAmplitudeAngularEta A ν := by
  unfold lowFrequencyAmplitudeAngularEta
  positivity

/-- A frequency-independent relative vertical cone is approached UNIFORMLY
over the entire actual fixed-real-part inverse-log curve. -/
theorem low_frequency_amplitude_angular_scaled_geometry (A : ℝ) {ν : ℝ}
    (hν : 0 < ν) (hν1 : ν ≤ 1) {Z : ℂ} (hZ : Z ∈ exteriorAnalyticDomain) (hZA : Z.re=A) :
    |(-(ν:ℂ)*exteriorAnalyticRho Z).re| ≤ lowFrequencyAmplitudeAngularEta A ν*
      (1+‖-(ν:ℂ)*exteriorAnalyticRho Z‖) := by
  let r := exteriorAnalyticRho Z
  let w : ℂ := -(ν:ℂ)*r
  have hi := exterior_analytic_inverse Z hZ
  have hr : r-1 ≠ 0 := Complex.slitPlane_ne_zero hi.1
  have he : r.re+Real.log ‖r-1‖=A := by
    simpa only [exterior_tortoise_re,hZA] using congrArg Complex.re hi.2
  have hl := low_frequency_amplitude_angular_log_lower A hZ hZA
  have hwr : w.re= -ν*r.re := by simp [w,Complex.mul_re]
  have hconstraint := spherical_sheet_actual_constraint hν hZ
  rw [hZA] at hconstraint
  change w.re= -ν*A+ν*Real.log ‖w+(ν:ℂ)‖-ν*Real.log ν at hconstraint
  have hnon : w+(ν:ℂ) ≠ 0 := by
    have hh : w+(ν:ℂ)= -(ν:ℂ)*(r-1) := by dsimp [w]; ring
    rw [hh]
    exact mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν.ne')) hr
  have hn : ‖w+(ν:ℂ)‖ ≤ ‖w‖+ν := by
    simpa [Real.norm_eq_abs,abs_of_pos hν] using norm_add_le w (ν:ℂ)
  have hlog : Real.log ‖w+(ν:ℂ)‖ ≤ ‖w‖ := by
    have h := Real.log_le_sub_one_of_pos (norm_pos_iff.mpr hnon)
    linarith
  have hup : w.re ≤ ν*‖w‖+ν*|A|+|ν*Real.log ν| := by
    nlinarith [mul_le_mul_of_nonneg_left hlog hν.le,
      mul_le_mul_of_nonneg_left (neg_le_abs A) hν.le,neg_le_abs (ν*Real.log ν)]
  have hlo : -w.re ≤ ν*(|A|+|min 0 (A-2)|) := by
    have hh : r.re ≤ A-min 0 (A-2) := by linarith
    rw [hwr]
    nlinarith [mul_le_mul_of_nonneg_left hh hν.le,
      mul_le_mul_of_nonneg_left (le_abs_self A) hν.le,
      mul_le_mul_of_nonneg_left (neg_le_abs (min 0 (A-2))) hν.le]
  change |w.re| ≤ lowFrequencyAmplitudeAngularEta A ν*(1+‖w‖)
  apply abs_le.mpr
  constructor
  · have hh := low_frequency_amplitude_angular_eta_nonneg A hν.le
    unfold lowFrequencyAmplitudeAngularEta at hh ⊢
    nlinarith [norm_nonneg w,abs_nonneg (ν*Real.log ν)]
  · unfold lowFrequencyAmplitudeAngularEta
    have heν : ν ≤ lowFrequencyAmplitudeAngularEta A ν := by
      unfold lowFrequencyAmplitudeAngularEta
      nlinarith [mul_nonneg hν.le (abs_nonneg A),
        mul_nonneg hν.le (abs_nonneg (min 0 (A-2))),abs_nonneg (ν*Real.log ν)]
    have heA : ν*|A|+|ν*Real.log ν| ≤ lowFrequencyAmplitudeAngularEta A ν := by
      unfold lowFrequencyAmplitudeAngularEta
      nlinarith [mul_nonneg hν.le (abs_nonneg (min 0 (A-2)))]
    have ht := mul_le_mul_of_nonneg_right heν (norm_nonneg w)
    unfold lowFrequencyAmplitudeAngularEta at ht heA
    nlinarith

theorem low_frequency_amplitude_angular_eta_zero (A : ℝ) :
    Tendsto (lowFrequencyAmplitudeAngularEta A) (𝓝[>] 0) (𝓝 0) := by
  have hm := Real.continuous_mul_log.tendsto (0:ℝ)
  have ha := hm.abs
  have ht : Tendsto (fun ν : ℝ => ν*(1+|A|+|min 0 (A-2)|)) (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_id : Tendsto (fun ν : ℝ => ν) (𝓝 0) (𝓝 0)).mul_const (1+|A|+|min 0 (A-2)|)
  have h := ht.add ha
  simpa only [lowFrequencyAmplitudeAngularEta,zero_mul,Real.log_zero,abs_zero,add_zero] using
    h.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)

end RWZ
