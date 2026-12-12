import RWZ.LowFrequencyAmplitudeBankZeroContourField

namespace RWZ
open Set Filter ExteriorJost Metric
open scoped Topology

noncomputable def lowFrequencyAmplitudeZeroContourLogWeight (Z : ℂ) : ℝ :=
  1+Real.log (1+‖Z‖)

theorem low_frequency_amplitude_zero_contour_log_weight_one (Z : ℂ) :
    1≤lowFrequencyAmplitudeZeroContourLogWeight Z := by
  have h := Real.log_nonneg (show 1≤1+‖Z‖ by linarith [norm_nonneg Z])
  dsimp [lowFrequencyAmplitudeZeroContourLogWeight]
  linarith

/-- An outer logarithmic seed bound and actual holomorphy supply the
global bound on a closed right strip. No compact or ray seed bound is an
extra caller premise. -/
theorem low_frequency_amplitude_zero_contour_seed_strip {δ : ℝ} (hδ : 0<δ)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g {Z:ℂ | 0<Z.re})
    (hb : ∃ R D : ℝ,0<R ∧ 0<D ∧ ∀ Z : ℂ,δ≤Z.re → R≤‖Z‖ →
      ‖g Z‖≤D*lowFrequencyAmplitudeZeroContourLogWeight Z) :
    ∃ B : ℝ,0<B ∧ ∀ Z : ℂ,δ≤Z.re → ‖g Z‖≤B*lowFrequencyAmplitudeZeroContourLogWeight Z := by
  obtain ⟨R,D,hR,hD,hbound⟩ := hb
  let S := closedBall (0:ℂ) R ∩ {Z:ℂ | δ≤Z.re}
  have hS : IsCompact S := (isCompact_closedBall (0:ℂ) R).inter_right
    (isClosed_le continuous_const Complex.continuous_re)
  have hc : ContinuousOn g S := hg.continuousOn.mono (fun Z hZ => hδ.trans_le hZ.2)
  obtain ⟨K,hK⟩ := hS.bddAbove_image hc.norm
  let B := D+|K|+1
  have hB : 0<B := by dsimp [B];positivity
  refine ⟨B,hB,fun Z hZ => ?_⟩
  have hH := low_frequency_amplitude_zero_contour_log_weight_one Z
  by_cases hn : R≤‖Z‖
  · exact (hbound Z hZ hn).trans (mul_le_mul_of_nonneg_right
      (by dsimp [B];linarith [abs_nonneg K]) (by linarith))
  · have hm : Z∈S := ⟨by simpa only [mem_closedBall,dist_zero_right] using (lt_of_not_ge hn).le,hZ⟩
    have hk := hK ⟨Z,hm,rfl⟩
    have hBK : K≤B := by dsimp [B];linarith [le_abs_self K]
    exact hk.trans (hBK.trans (by nlinarith))

/-- A single holomorphic outer-log seed gives continuous, genuinely
log-dominated seeds on BOTH full parameter lines. This is functional
seed data, not an assertion about an unproved frequency remainder. -/
theorem low_frequency_amplitude_zero_contour_seed_ray {δ A σ : ℝ} (hδ : 0<δ)
    (hA : δ≤A) (hσ : σ=1 ∨ σ= -1) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g {Z:ℂ | 0<Z.re})
    (hb : ∃ R D : ℝ,0<R ∧ 0<D ∧ ∀ Z : ℂ,δ≤Z.re → R≤‖Z‖ →
      ‖g Z‖≤D*lowFrequencyAmplitudeZeroContourLogWeight Z) :
    Continuous (fun t : ℝ => g (exteriorRayPoint A 0 σ t)) ∧
      ∃ B : ℝ,0<B ∧ ∀ t : ℝ,‖g (exteriorRayPoint A 0 σ t)‖≤B*lowFrequencyAmplitudeResolventLogWeight t := by
  have hAp : 0<A := hδ.trans_le hA
  obtain ⟨B,hB,hbound⟩ := low_frequency_amplitude_zero_contour_seed_strip hδ hg hb
  have hZ (t : ℝ) : 0<(exteriorRayPoint A 0 σ t).re := by simpa [exterior_ray_re] using hAp
  have hray : Continuous (fun t : ℝ => exteriorRayPoint A 0 σ t) := by
    unfold exteriorRayPoint
    fun_prop
  have hc : Continuous (fun t : ℝ => g (exteriorRayPoint A 0 σ t)) :=
    continuous_iff_continuousAt.mpr (fun t => (hg _ (hZ t)).continuousAt.comp hray.continuousAt)
  have hlA : 0≤Real.log (1+A) := Real.log_nonneg (by linarith)
  refine ⟨hc,B*(1+Real.log (1+A)),by positivity,fun t => ?_⟩
  have hv : ‖speed σ‖=1 := by rcases hσ with rfl|rfl <;> simp [speed]
  have he : exteriorRayPoint A 0 σ t=(A:ℂ)+(t:ℂ)*speed σ := by simp [exteriorRayPoint,speed];ring
  have hn : ‖exteriorRayPoint A 0 σ t‖≤A+|t| := by
    rw [he]
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hAp,hv,mul_one] using norm_add_le (A:ℂ) ((t:ℂ)*speed σ)
  have hl := Real.log_le_log (by positivity : (0:ℝ)<1+‖exteriorRayPoint A 0 σ t‖)
    (show 1+‖exteriorRayPoint A 0 σ t‖≤(1+A)*(1+|t|) by nlinarith [abs_nonneg t])
  rw [Real.log_mul (by positivity : (1+A)≠0) (by positivity : (1+|t|)≠0)] at hl
  have hw : lowFrequencyAmplitudeZeroContourLogWeight (exteriorRayPoint A 0 σ t)≤
      (1+Real.log (1+A))*lowFrequencyAmplitudeResolventLogWeight t := by
    dsimp [lowFrequencyAmplitudeZeroContourLogWeight,lowFrequencyAmplitudeResolventLogWeight] at *
    nlinarith [Real.log_nonneg (show 1≤1+|t| by linarith [abs_nonneg t])]
  exact (hbound _ (by simpa [exterior_ray_re] using hA)).trans
    ((mul_le_mul_of_nonneg_left hw hB.le).trans_eq (by ring))

end RWZ
