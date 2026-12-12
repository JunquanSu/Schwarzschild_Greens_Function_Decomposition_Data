import RWZ.LowFrequencyAmplitudeBankZeroContourFarFields

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

/-- The actual static response column has at most linear radial
growth throughout the far spatial RHP, at every fixed physical anchor.
This is uniform in direction, rather than a separate vertical estimate. -/
theorem low_frequency_amplitude_zero_contour_far_green (ell : ℕ) (hell : 2≤ell)
    {a : ℂ} (ha : 0<a.re) :
    ∃ R D : ℝ,4<R ∧ 0<D ∧ ∀ Z : ℂ,0<Z.re → R≤‖Z‖ →
      ‖lowFrequencyAmplitudeZeroResponseGreen ell a Z*lowFrequencyAmplitudeZeroResponseM ell Z/
        lowFrequencyAmplitudeZeroResponseM ell a‖≤D*‖exteriorAnalyticRho Z‖ := by
  obtain ⟨R,B,hR,hB,hfields⟩ := low_frequency_amplitude_zero_contour_far_fields ell hell
  let C := B+‖lowFrequencyAmplitudeZeroResponseHScale ell a‖+‖lowFrequencyAmplitudeZeroResponseVScale ell a‖
  have hC : 0<C := by dsimp [C];positivity
  have hHa : ‖lowFrequencyAmplitudeZeroResponseHScale ell a‖≤C := by dsimp [C];linarith [norm_nonneg (lowFrequencyAmplitudeZeroResponseVScale ell a)]
  have hVa : ‖lowFrequencyAmplitudeZeroResponseVScale ell a‖≤C := by dsimp [C];linarith [norm_nonneg (lowFrequencyAmplitudeZeroResponseHScale ell a)]
  let L := ‖exteriorAnalyticRho a‖+1
  have hL : 0<L := by dsimp [L];positivity
  let K := staticInfinityNormalization ell
  have hK : 0<K := static_infinity_normalization_positive ell
  let D := C^2*(L^(2*ell+1)+1)/K
  have hD : 0<D := by dsimp [D];positivity
  refine ⟨R,D,hR,hD,?_⟩
  intro Z hZ hn
  have hs := hfields Z hZ hn
  let ra := exteriorAnalyticRho a
  let rz := exteriorAnalyticRho Z
  have hzr : 0<‖rz‖ := by change 0<‖exteriorAnalyticRho Z‖;linarith [hs.1]
  have hrad : ‖ra‖≤L*‖rz‖ := by
    have hp := mul_le_mul_of_nonneg_left hs.1 hL.le
    dsimp [L,ra,rz] at *
    linarith
  have hratio : ‖ra/rz‖≤L := by rw [norm_div];exact (div_le_iff₀ hzr).mpr hrad
  have hpower := pow_le_pow_left₀ (norm_nonneg (ra/rz)) hratio (2*ell)
  have hHZ : ‖lowFrequencyAmplitudeZeroResponseHScale ell Z‖≤C := hs.2.2.1.trans (by dsimp [C];linarith [norm_nonneg (lowFrequencyAmplitudeZeroResponseHScale ell a),norm_nonneg (lowFrequencyAmplitudeZeroResponseVScale ell a)])
  have hVZ : ‖lowFrequencyAmplitudeZeroResponseVScale ell Z‖≤C := hs.2.2.2.1.trans (by dsimp [C];linarith [norm_nonneg (lowFrequencyAmplitudeZeroResponseHScale ell a),norm_nonneg (lowFrequencyAmplitudeZeroResponseVScale ell a)])
  have hfirst : ‖lowFrequencyAmplitudeZeroResponseHScale ell a*lowFrequencyAmplitudeZeroResponseVScale ell Z*
      ra*(ra/rz)^(2*ell)‖≤C^2*L^(2*ell+1)*‖rz‖ := by
    simp only [norm_mul,norm_pow]
    calc
      _ ≤ (C*C)*(L*‖rz‖)*L^(2*ell) := mul_le_mul
        (mul_le_mul (mul_le_mul hHa hVZ (norm_nonneg _) hC.le) hrad (norm_nonneg _) (by positivity))
        hpower (by positivity) (by positivity)
      _ = _ := by rw [pow_succ];ring
  have hsecond : ‖lowFrequencyAmplitudeZeroResponseVScale ell a*lowFrequencyAmplitudeZeroResponseHScale ell Z*rz‖≤C^2*‖rz‖ := by
    simp only [norm_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hVa hHZ (norm_nonneg _) hC.le) (norm_nonneg _)).trans_eq (by ring)
  rw [low_frequency_amplitude_zero_response_scale_identity ell ha hZ,norm_div,norm_neg,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hK]
  exact (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hfirst hsecond)) hK.le).trans_eq
    (by dsimp [D,K,ra,rz];ring)

end RWZ
