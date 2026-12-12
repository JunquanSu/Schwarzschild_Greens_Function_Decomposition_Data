import RWZ.LowFrequencyAmplitudeBankZeroContourComparison

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_zero_contour_real_integrable (ell : ℕ) (hell : 2≤ell)
    {a : ℂ} (ha : 0<a.re) {δ : ℝ} (hδ : 0<δ) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g {Z:ℂ | 0<Z.re})
    (hb : ∃ R D : ℝ,0<R ∧ 0<D ∧ ∀ Z : ℂ,δ≤Z.re → R≤‖Z‖ →
      ‖g Z‖≤D*lowFrequencyAmplitudeZeroContourLogWeight Z) :
    ∃ R : ℝ,0<R ∧ δ≤R ∧ IntegrableOn (fun x : ℝ =>
      lowFrequencyAmplitudeZeroContourDensity ell a g (x:ℂ)) (Ioi R) := by
  obtain ⟨R,C,hR,hC,hbound⟩ := low_frequency_amplitude_zero_contour_coordinate_bound ell hell ha hδ hg hb
  have hi := (low_frequency_amplitude_resolvent_log_moment (C:=1) (by norm_num)).const_mul (2*C)
  have hc : ContinuousOn (fun x : ℝ => lowFrequencyAmplitudeZeroContourDensity ell a g (x:ℂ)) (Ioi (max R δ)) := by
    intro x hx
    have hxp : 0<x := (by linarith : (0:ℝ)<R).trans ((le_max_left _ _).trans_lt hx)
    exact ((low_frequency_amplitude_zero_contour_density_analytic ell hell a hg (x:ℂ) hxp).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  refine ⟨max R δ,lt_of_lt_of_le (by linarith) (le_max_left _ _),le_max_right _ _,?_⟩
  apply hi.integrableOn.mono' (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hxR : R<x := (le_max_left _ _).trans_lt hx
  have hxδ : δ≤x := (le_max_right _ _).trans hx.le
  have hx1 : 1≤x := by linarith
  have hxp : 0<x := by linarith
  have hH : 0≤lowFrequencyAmplitudeResolventLogWeight x := by
    linarith [low_frequency_amplitude_resolvent_log_weight_one x]
  have hh := hbound (x:ℂ) hxδ (by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hxp] using hxR.le)
  simp only [lowFrequencyAmplitudeZeroContourLogWeight,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hxp] at hh
  have hd : C/x^2≤2*C/(1+x^2) := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith [mul_nonneg hC.le (show 0≤x^2-1 by nlinarith)])
  have hw : ‖lowFrequencyAmplitudeVerticalWeight 1 x‖=1/(1+x^2) := by
    simp only [lowFrequencyAmplitudeVerticalWeight,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (show (0:ℝ)<1/(1+x^2) by positivity)]
  calc
    _ ≤ C*lowFrequencyAmplitudeResolventLogWeight x/x^2 := by
      simpa only [lowFrequencyAmplitudeResolventLogWeight,abs_of_pos hxp] using hh
    _ = (C/x^2)*lowFrequencyAmplitudeResolventLogWeight x := by ring
    _ ≤ (2*C/(1+x^2))*lowFrequencyAmplitudeResolventLogWeight x := mul_le_mul_of_nonneg_right hd hH
    _ = _ := by rw [hw];ring

noncomputable def lowFrequencyAmplitudeZeroContourInfinity (ell : ℕ) (a : ℂ) (g : ℂ → ℂ) : ℂ :=
  limUnder atTop (fun x : ℝ => lowFrequencyAmplitudeZeroContourPrimitive ell a g (x:ℂ))

theorem low_frequency_amplitude_zero_contour_real_limit (ell : ℕ) (hell : 2≤ell)
    {a : ℂ} (ha : 0<a.re) {δ : ℝ} (hδ : 0<δ) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g {Z:ℂ | 0<Z.re})
    (hb : ∃ R D : ℝ,0<R ∧ 0<D ∧ ∀ Z : ℂ,δ≤Z.re → R≤‖Z‖ →
      ‖g Z‖≤D*lowFrequencyAmplitudeZeroContourLogWeight Z) :
    Tendsto (fun x : ℝ => lowFrequencyAmplitudeZeroContourPrimitive ell a g (x:ℂ)) atTop
      (𝓝 (lowFrequencyAmplitudeZeroContourInfinity ell a g)) := by
  obtain ⟨R,hR,_hδR,hi⟩ := low_frequency_amplitude_zero_contour_real_integrable ell hell ha hδ hg hb
  apply tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (a:=R)
    (f':=fun x : ℝ => lowFrequencyAmplitudeZeroContourDensity ell a g (x:ℂ))
  · intro x hx
    have hxp : 0<x := hR.trans hx
    exact (low_frequency_amplitude_zero_contour_primitive_derivative ell hell a hg (Z:=(x:ℂ)) hxp).comp_ofReal
  · exact hi


end RWZ
