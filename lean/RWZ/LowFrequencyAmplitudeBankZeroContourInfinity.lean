import RWZ.LowFrequencyAmplitudeBankZeroContourReal

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

theorem low_frequency_amplitude_zero_contour_log_ratio_limit :
    Tendsto (fun x : ℝ => (1+Real.log (1+x))/x) atTop (𝓝 0) := by
  have hl := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_left atTop (1:ℝ) tendsto_id)
  simp only [Function.comp_def,pow_one,one_mul] at hl
  have he (x : ℝ) : 1+x+(-1)=x := by ring
  simp only [he] at hl
  have hh := tendsto_inv_atTop_zero.add hl
  simp only [add_zero] at hh
  apply hh.congr'
  exact Eventually.of_forall (fun x => by simp only [id_eq];ring)

/-- One common infinity value of the actual static-response primitive
on EVERY path escaping in the closed right strip. It is derived from
real ordinary L1 and a norm-safe chord, never separate ray constants. -/
theorem low_frequency_amplitude_zero_contour_path_limit (ell : ℕ) (hell : 2≤ell)
    {a : ℂ} (ha : 0<a.re) {δ : ℝ} (hδ : 0<δ) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g {Z:ℂ | 0<Z.re})
    (hb : ∃ R D : ℝ,0<R ∧ 0<D ∧ ∀ Z : ℂ,δ≤Z.re → R≤‖Z‖ →
      ‖g Z‖≤D*lowFrequencyAmplitudeZeroContourLogWeight Z)
    {ι : Type*} {l : Filter ι} {w : ι→ℂ}
    (hw : ∀ᶠ i in l,δ≤(w i).re) (hn : Tendsto (fun i => ‖w i‖) l atTop) :
    Tendsto (fun i => lowFrequencyAmplitudeZeroContourPrimitive ell a g (w i)) l
      (𝓝 (lowFrequencyAmplitudeZeroContourInfinity ell a g)) := by
  obtain ⟨R,C,_hR,_hC,hbound⟩ := low_frequency_amplitude_zero_contour_primitive_comparison ell hell ha hδ hg hb
  have hm := (low_frequency_amplitude_zero_contour_log_ratio_limit.comp hn).const_mul C
  simp only [mul_zero,Function.comp_def] at hm
  have he : Tendsto (fun i => lowFrequencyAmplitudeZeroContourPrimitive ell a g (w i)-
      lowFrequencyAmplitudeZeroContourPrimitive ell a g (‖w i‖:ℂ)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun i => norm_nonneg _)) ?_ hm
    filter_upwards [hw,hn.eventually_ge_atTop R] with i hi hni
    simpa only [lowFrequencyAmplitudeZeroContourLogWeight,mul_div_assoc] using hbound _ hi hni
  have hr := (low_frequency_amplitude_zero_contour_real_limit ell hell ha hδ hg hb).comp hn
  simpa only [zero_add,Function.comp_def,sub_add_cancel] using he.add hr

theorem low_frequency_amplitude_zero_contour_ray_limit (ell : ℕ) (hell : 2≤ell)
    {a : ℂ} (ha : 0<a.re) {δ A σ : ℝ} (hδ : 0<δ) (hA : δ≤A) (hσ : σ=1 ∨ σ= -1)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g {Z:ℂ | 0<Z.re})
    (hb : ∃ R D : ℝ,0<R ∧ 0<D ∧ ∀ Z : ℂ,δ≤Z.re → R≤‖Z‖ →
      ‖g Z‖≤D*lowFrequencyAmplitudeZeroContourLogWeight Z) :
    Tendsto (fun u : ℝ => lowFrequencyAmplitudeZeroContourPrimitive ell a g (exteriorRayPoint A 0 σ u)) atTop
      (𝓝 (lowFrequencyAmplitudeZeroContourInfinity ell a g)) := by
  have hw : ∀ᶠ u : ℝ in atTop,δ≤(exteriorRayPoint A 0 σ u).re :=
    Eventually.of_forall (fun u => by simpa [exterior_ray_re] using hA)
  have hn : Tendsto (fun u : ℝ => ‖exteriorRayPoint A 0 σ u‖) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    have him : |(exteriorRayPoint A 0 σ u).im|=u := by
      rcases hσ with rfl|rfl <;> simp [exteriorRayPoint,abs_of_nonneg hu]
    simpa only [him,id_eq] using Complex.abs_im_le_norm (exteriorRayPoint A 0 σ u)
  exact low_frequency_amplitude_zero_contour_path_limit ell hell ha hδ hg hb hw hn

end RWZ
