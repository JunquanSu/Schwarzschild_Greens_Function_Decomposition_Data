import RWZ.LowFrequencyAmplitudeBankZeroContourFarGreen

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

/-- Actual spatial response density decays as inverse square radius,
uniformly over the far RHP. The seed factor remains literal and is not
replaced by a desired frequency remainder or assumed solution. -/
theorem low_frequency_amplitude_zero_contour_far_density (ell : ℕ) (hell : 2≤ell)
    {a : ℂ} (ha : 0<a.re) :
    ∃ R C : ℝ,4<R ∧ 0<C ∧ ∀ (g : ℂ → ℂ) (Z : ℂ),0<Z.re → R≤‖Z‖ →
      ‖lowFrequencyAmplitudeZeroContourDensity ell a g Z‖≤C*‖g Z‖/‖Z‖^2 := by
  obtain ⟨R0,D,hR0,hD,hgreen⟩ := low_frequency_amplitude_zero_contour_far_green ell hell ha
  obtain ⟨R1,B,hR1,hB,hfields⟩ := low_frequency_amplitude_zero_contour_far_fields ell hell
  let M := lowFrequencyAmplitudeZeroResponseM ell a
  have hM : M≠0 := low_frequency_amplitude_zero_response_M_ne_zero ell ha
  have hMp : 0<‖M‖ := norm_pos_iff.mpr hM
  refine ⟨max R0 R1,4*D*B*‖M‖,lt_of_lt_of_le hR0 (le_max_left _ _),by positivity,?_⟩
  intro g Z hZ hn
  have hs := hfields Z hZ ((le_max_right _ _).trans hn)
  have hg := hgreen Z hZ ((le_max_left _ _).trans hn)
  let r := exteriorAnalyticRho Z
  have hr : 0<‖r‖ := by change 0<‖exteriorAnalyticRho Z‖;linarith [hs.1]
  have hz : 0<‖Z‖ := (by linarith : (0:ℝ)<R0).trans_le ((le_max_left _ _).trans hn)
  have he : lowFrequencyAmplitudeZeroContourDensity ell a g Z=
      (lowFrequencyAmplitudeZeroResponseGreen ell a Z*lowFrequencyAmplitudeZeroResponseM ell Z/M)*
        lowFrequencyAmplitudeSheetPerturbation ell 0 Z*g Z*M := by
    unfold lowFrequencyAmplitudeZeroContourDensity
    calc
      _ = (lowFrequencyAmplitudeZeroResponseGreen ell a Z*lowFrequencyAmplitudeSheetPerturbation ell 0 Z*
          lowFrequencyAmplitudeZeroResponseM ell Z*g Z)*(M⁻¹*M) := by rw [inv_mul_cancel₀ hM,mul_one]
      _ = _ := by simp only [div_eq_mul_inv];ring
  rw [he,norm_mul,norm_mul,norm_mul]
  calc
    _ ≤ ((D*‖r‖)*(B/‖r‖^3))*‖g Z‖*‖M‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul hg hs.2.2.2.2 (norm_nonneg _) (by positivity)) (norm_nonneg _)) (norm_nonneg _)
    _ = (D*B*‖M‖)*‖g Z‖/‖r‖^2 := by field_simp [hr.ne'];ring
    _ ≤ (D*B*‖M‖)*‖g Z‖/(‖Z‖/2)^2 := div_le_div_of_nonneg_left (by positivity)
      (by positivity) (pow_le_pow_left₀ (by positivity) hs.2.1 2)
    _ = _ := by field_simp;ring

end RWZ
