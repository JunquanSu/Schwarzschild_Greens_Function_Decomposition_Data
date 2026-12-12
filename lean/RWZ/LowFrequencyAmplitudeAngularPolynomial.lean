import RWZ.LowFrequencyAmplitudeAngularGeometry
import RWZ.LowFrequencyAmplitudeImaginary
import RWZ.PolynomialImaginaryConeBound

namespace RWZ
open Set Filter Complex Polynomial
open scoped Topology

/-- Geometric input to the whole relative cone theorem. The complex s
varies in a fixed nonzero opening about -nu, on the actual inverse sheet. -/
theorem low_frequency_amplitude_angular_complex_geometry (A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ν : ℝ in 𝓝[>] 0, ∀ s : ℂ, s.re= -ν → |s.im| ≤ (δ/2)*ν →
      ∀ Z : ℂ, Z ∈ exteriorAnalyticDomain → Z.re=A →
        |(s*exteriorAnalyticRho Z).re| ≤ δ*(1+‖s*exteriorAnalyticRho Z‖) := by
  have he := (low_frequency_amplitude_angular_eta_zero A).eventually
    (eventually_le_nhds (half_pos hδ))
  filter_upwards [he,self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with ν hην hν hν1 s hs him Z hZ hZA
  change 0 < ν at hν
  let r := exteriorAnalyticRho Z
  let w0 : ℂ := -(ν:ℂ)*r
  let w : ℂ := s*r
  have hgeo := low_frequency_amplitude_angular_scaled_geometry A hν hν1.le hZ hZA
  have hη := low_frequency_amplitude_angular_eta_nonneg A hν.le
  have hn0 : ‖w0‖=ν*‖r‖ := by simp [w0,norm_mul,Real.norm_eq_abs,abs_of_pos hν]
  have hns : ν ≤ ‖s‖ := by simpa [hs,abs_of_pos hν] using Complex.abs_re_le_norm s
  have hn : ‖w0‖ ≤ ‖w‖ := by
    rw [hn0]
    simpa only [w,norm_mul] using mul_le_mul_of_nonneg_right hns (norm_nonneg r)
  have hw : w.re=w0.re-s.im*r.im := by simp [w,w0,Complex.mul_re,hs]
  have hr : |w.re| ≤ |w0.re|+|s.im| * ‖r‖ := by
    rw [hw]
    exact (abs_sub _ _).trans (add_le_add_left
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm r) (abs_nonneg s.im)) _)
  have hpart : |s.im| * ‖r‖ ≤ (δ/2)*‖w0‖ := by
    rw [hn0]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right him (norm_nonneg r)
  have hleft : |w0.re| ≤ (δ/2)*(1+‖w‖) := hgeo.trans
    ((mul_le_mul_of_nonneg_left (by linarith : 1+‖w0‖ ≤ 1+‖w‖) hη).trans
      (mul_le_mul_of_nonneg_right hην (by positivity)))
  have hright := hpart.trans (mul_le_mul_of_nonneg_left hn (half_pos hδ).le)
  change |w.re| ≤ δ*(1+‖w‖)
  nlinarith

/-- Actual complex-frequency sheet lower bound, all inverse points with
fixed ReZ=A. The opening and lower constant are derived from the frozen
generic finite-root cone theorem and actual spherical no-imaginary roots.
This is stronger in domain than the old real-negative-frequency estimate;
it does not assert the physical UP matching or a branch remainder. -/
theorem low_frequency_amplitude_angular_actual_polynomial_lower (ell : ℕ) (A : ℝ) :
    ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ s : ℂ, s.re= -ν → |s.im| ≤ κ*ν →
        ∀ Z : ℂ, Z ∈ exteriorAnalyticDomain → Z.re=A →
          c*(1+‖s*exteriorAnalyticRho Z‖)^ell ≤
            ‖(lowFrequencyAmplitudeComplexPolynomial ell).eval (s*exteriorAnalyticRho Z)‖ := by
  have hp : lowFrequencyAmplitudeComplexPolynomial ell ≠ 0 :=
    ((low_frequency_amplitude_polynomial_monic ell).map _).ne_zero
  have hi (y : ℝ) : (lowFrequencyAmplitudeComplexPolynomial ell).eval (Complex.I*(y:ℂ)) ≠ 0 := by
    simpa only [mul_comm] using low_frequency_amplitude_imaginary_ne_zero ell y
  obtain ⟨δ,c,hδ,hc,hl⟩ := PolynomialImaginaryConeBound.polynomial_lower_bound
    (lowFrequencyAmplitudeComplexPolynomial ell) hp hi
  have hd : (lowFrequencyAmplitudeComplexPolynomial ell).natDegree=ell := by
    simpa [lowFrequencyAmplitudeComplexPolynomial] using low_frequency_amplitude_polynomial_degree ell
  refine ⟨δ/2,c,half_pos hδ,hc,?_⟩
  filter_upwards [low_frequency_amplitude_angular_complex_geometry A hδ] with ν hν s hs him Z hZ hZA
  simpa only [hd] using hl (s*exteriorAnalyticRho Z) (hν s hs him Z hZ hZA)

end RWZ
