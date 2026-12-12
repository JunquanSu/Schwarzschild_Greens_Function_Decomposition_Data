import RWZ.LowFrequencyAmplitudeVerticalAsymptotic

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

/-- SAME actual spatial Jost two rows, normalized by its prescribed
outgoing exponential at the vertical endpoint. Re(s)>0 is not assumed. -/
theorem low_frequency_amplitude_vertical_actual_unit_rows (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) {s : ℂ} (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) :
    Tendsto (fun t => spatialJost .axial ell σ s (exteriorRayPoint A 0 σ t)/
      Complex.exp (-s*exteriorRayPoint A 0 σ t)) atTop (𝓝 1) ∧
    Tendsto (fun t => deriv (spatialJost .axial ell σ s) (exteriorRayPoint A 0 σ t)/
      Complex.exp (-s*exteriorRayPoint A 0 σ t)) atTop (𝓝 (-s)) := by
  have hu := outgoing_unit_rows .axial ell hell hA hσ hs hd
  constructor
  · simpa only [spatial_jost_ray] using hu.1
  · have he (t : ℝ) : deriv (spatialJost .axial ell σ s) (exteriorRayPoint A 0 σ t)=
        outgoingPrime .axial ell A σ s t :=
      (spatial_jost_derivative_ray .axial ell hell hA hσ hs hd t).deriv
    have h := hu.2.const_mul (-s)
    simp only [mul_one] at h
    apply h.congr'
    exact Eventually.of_forall (fun t => by
      dsimp only
      rw [he t]
      field_simp [hs,Complex.exp_ne_zero _]
      ring)

/-- Normalized actual flux tends to zero, by cancellation of the two
proved ordinary spatial rows. No terminal-flux assumption is supplied. -/
theorem low_frequency_amplitude_vertical_actual_flux_normalized_zero (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) {s : ℂ} (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) :
    Tendsto (fun t => lowFrequencyAmplitudeSheetActualFlux ell σ s (exteriorRayPoint A 0 σ t)/
      (Complex.exp (-s*exteriorRayPoint A 0 σ t))^2) atTop (𝓝 0) := by
  have hM := low_frequency_amplitude_vertical_reference_unit_rows ell s hA hσ
  have hU := low_frequency_amplitude_vertical_actual_unit_rows ell hell hA hσ hs hd
  have h := (hM.1.mul (hU.2.const_mul (s^ell))).sub ((hU.1.const_mul (s^ell)).mul hM.2)
  have he : s^ell*(s^ell*(-s))-(s^ell*1)*(-s*s^ell)=0 := by ring
  rw [he] at h
  apply h.congr'
  exact Eventually.of_forall (fun t => by
    dsimp [lowFrequencyAmplitudeSheetActualFlux]
    simp only [div_eq_mul_inv,inv_pow]
    ring)

/-- ACTUAL unnormalized vertical flux endpoint at a nonzero NIA
frequency, both genuine banks. The oscillatory exponential has fixed norm;
its two-row cancellation, rather than an assumed decay, proves the limit. -/
theorem low_frequency_amplitude_actual_nia_flux_endpoint (ell : ℕ) (hell : 2 ≤ ell)
    {A σ : ℝ} (hA : 0 < A) (hσ : σ=1 ∨ σ= -1) {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun t => lowFrequencyAmplitudeSheetActualFlux ell σ (-(ν:ℂ)) (exteriorRayPoint A 0 σ t))
      atTop (𝓝 0) := by
  have hs : -(ν:ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν.ne')
  have hd : 0 ≤ (damping (-(ν:ℂ)) σ).re := by simp [damping,speed,Complex.mul_re]
  have h := (low_frequency_amplitude_vertical_actual_flux_normalized_zero ell hell hA hσ hs hd).norm
  have hp (t : ℝ) : ‖Complex.exp (-(-(ν:ℂ))*exteriorRayPoint A 0 σ t)‖=Real.exp (ν*A) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re,exterior_ray_re]
  have ht := h.mul_const ((Real.exp (ν*A))^2)
  simp only [norm_zero,zero_mul] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply ht.congr'
  exact Eventually.of_forall (fun t => by
    dsimp only
    rw [norm_div,norm_pow,hp]
    exact div_mul_cancel₀ _ (pow_ne_zero 2 (Real.exp_ne_zero _)))

end RWZ
