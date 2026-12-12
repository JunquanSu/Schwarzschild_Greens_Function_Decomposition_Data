import RWZ.LowFrequencyAmplitudeBankGeometry
import RWZ.LowFrequencyAmplitudeAngularPolynomial
import RWZ.SphericalRHPSeparation

namespace RWZ
open Set Filter Complex Polynomial ExteriorJost
open scoped Topology

/-- Actual spherical lower bound on a WHOLE relative right half-plane
cone. The frozen right-half-plane and near-imaginary estimates cover it. -/
theorem low_frequency_amplitude_bank_polynomial_region (ell : ℕ) :
    ∃ δ c : ℝ, 0<δ ∧ 0<c ∧ ∀ w : ℂ, -δ*(1+‖w‖) ≤ w.re →
      c*(1+‖w‖)^ell ≤ ‖(lowFrequencyAmplitudeComplexPolynomial ell).eval w‖ := by
  obtain ⟨cR,hcR,hR⟩ := SphericalRHPSeparation.actual_polynomial_lower ell
  have hp : lowFrequencyAmplitudeComplexPolynomial ell ≠ 0 :=
    ((low_frequency_amplitude_polynomial_monic ell).map _).ne_zero
  have hi (y : ℝ) : (lowFrequencyAmplitudeComplexPolynomial ell).eval (Complex.I*(y:ℂ)) ≠ 0 := by
    simpa only [mul_comm] using low_frequency_amplitude_imaginary_ne_zero ell y
  obtain ⟨δ,cI,hδ,hcI,hI⟩ := PolynomialImaginaryConeBound.polynomial_lower_bound
    (lowFrequencyAmplitudeComplexPolynomial ell) hp hi
  have hdegree : (lowFrequencyAmplitudeComplexPolynomial ell).natDegree=ell := by
    simpa [lowFrequencyAmplitudeComplexPolynomial] using low_frequency_amplitude_polynomial_degree ell
  refine ⟨δ,min cR cI,hδ,lt_min hcR hcI,?_⟩
  intro w hw
  by_cases hRe : 0≤w.re
  · exact (mul_le_mul_of_nonneg_right (min_le_left cR cI) (by positivity)).trans (hR w hRe)
  · have hcone : |w.re| ≤ δ*(1+‖w‖) := by rw [abs_of_neg (lt_of_not_ge hRe)]; linarith
    have h := hI w hcone
    rw [hdegree] at h
    exact (mul_le_mul_of_nonneg_right (min_le_right cR cI) (by positivity)).trans h

/-- Actual reference denominator control over ALL angular directions of
each compatible bank. Only physical ray t>=0 is used; no false extension
to the opposite half-ray or a prescribed frequency cone occurs. -/
theorem low_frequency_amplitude_bank_actual_polynomial_lower (ell : ℕ) (A : ℝ) (hA : 0<A) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ ν : ℝ in 𝓝[>] 0,
      ∀ s : ℂ, ‖s‖=ν → ∀ σ : ℝ, (σ=1 ∨ σ= -1) → 0≤(damping s σ).re →
        ∀ t : ℝ, 0≤t → c*(1+‖s*exteriorAnalyticRho (exteriorRayPoint A 0 σ t)‖)^ell ≤
          ‖(lowFrequencyAmplitudeComplexPolynomial ell).eval
            (s*exteriorAnalyticRho (exteriorRayPoint A 0 σ t))‖ := by
  obtain ⟨δ,c,hδ,hc,hP⟩ := low_frequency_amplitude_bank_polynomial_region ell
  refine ⟨c,hc,?_⟩
  have he := (low_frequency_amplitude_bank_eta_zero A).eventually (eventually_le_nhds hδ)
  filter_upwards [he,self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with ν hην hν hν1 s hsn σ hσ hd t ht
  change 0<ν at hν
  have hg := low_frequency_amplitude_bank_actual_geometry A hA hν hν1.le hsn hσ hd ht
  apply hP
  have hm := mul_le_mul_of_nonneg_right hην
    (show 0≤1+‖s*exteriorAnalyticRho (exteriorRayPoint A 0 σ t)‖ by positivity)
  nlinarith

end RWZ
