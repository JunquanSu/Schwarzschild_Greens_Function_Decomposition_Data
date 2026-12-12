import RWZ.LowFrequencyAmplitudeBankZeroContourField
import RWZ.LowFrequencyBranchFirstSpatialFar
import RWZ.PolynomialImaginaryConeDerivativeEstimate

namespace RWZ
open Set Filter ExteriorJost Polynomial
open scoped Topology

/-- Uniform SPATIAL far bounds on the actual static fields and actual
zero residual, throughout the RHP. The static-UP input is the SAME
canonical field in the immutable SpatialFar packet, not a per-ray limit. -/
theorem low_frequency_amplitude_zero_contour_far_fields (ell : ℕ) (hell : 2≤ell) :
    ∃ R B : ℝ,4<R ∧ 0<B ∧ ∀ Z : ℂ,0<Z.re → R≤‖Z‖ →
      1≤‖exteriorAnalyticRho Z‖ ∧ ‖Z‖/2≤‖exteriorAnalyticRho Z‖ ∧
        ‖lowFrequencyAmplitudeZeroResponseHScale ell Z‖≤B ∧
        ‖lowFrequencyAmplitudeZeroResponseVScale ell Z‖≤B ∧
        ‖lowFrequencyAmplitudeSheetPerturbation ell 0 Z‖≤B/‖exteriorAnalyticRho Z‖^3 := by
  obtain ⟨R0,hR0,hgeo⟩ := LowFrequencyBranchFirst.SpatialFar.actual_spatial_far_threshold ell
  obtain ⟨R1,C,hR1,hC,hup⟩ := LowFrequencyBranchFirst.SpatialFar.actual_common_profile_uniform_spatial_far ell hell
  let P := StaticHorizonComplex.polynomial ell
  let H := PolynomialImaginaryConeDerivative.coefficientMass P*2^(ell+1)
  let V := C+1
  let Q := 2*‖lowFrequencyAmplitudeResidualRatio ell 0‖
  let B := H+V+Q+1
  have hH : 0≤H := mul_nonneg (PolynomialImaginaryConeDerivative.coefficientMass_nonneg P) (by positivity)
  have hV : 0<V := by dsimp [V];linarith
  have hQ : 0≤Q := by dsimp [Q];positivity
  have hB : 0<B := by dsimp [B];linarith
  refine ⟨max (max R0 R1) 8,B,lt_of_lt_of_le (by norm_num) (le_max_right _ _),hB,?_⟩
  intro Z hZ hn
  let r := exteriorAnalyticRho Z
  have hrad := (hgeo Z hZ ((le_max_left _ _).trans ((le_max_left _ _).trans hn))).2
  have hn8 : 8≤‖Z‖ := (le_max_right _ _).trans hn
  have hr1 : 1≤‖r‖ := by linarith
  have hrp : 0<‖r‖ := by linarith
  have hHp : ‖P.eval r‖≤H*‖r‖^(ell+1) := by
    have he := PolynomialImaginaryConeDerivative.eval_norm_upper P (ell+1)
      (by rw [StaticHorizonComplex.polynomial_degree ell hell]) r
    calc
      _ ≤ PolynomialImaginaryConeDerivative.coefficientMass P*(2*‖r‖)^(ell+1) :=
        he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _)
          (PolynomialImaginaryConeDerivative.coefficientMass_nonneg P))
      _ = _ := by dsimp [H];rw [mul_pow];ring
  have hHb : ‖lowFrequencyAmplitudeZeroResponseHScale ell Z‖≤H := by
    change ‖P.eval r/r^(ell+1)‖≤H
    rw [norm_div,norm_pow]
    exact (div_le_iff₀ (pow_pos hrp _)).mpr hHp
  have hVb : ‖lowFrequencyAmplitudeZeroResponseVScale ell Z‖≤V := by
    have he := hup Z hZ ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
    have hd : C/‖r‖≤C := (div_le_iff₀ hrp).mpr (by nlinarith)
    have hs := norm_add_le (LowFrequencyBranchFirst.Forcing.commonZeroRatio ell Z-1) (1:ℂ)
    simp only [sub_add_cancel,norm_one] at hs
    exact hs.trans (by dsimp [V];change _≤C+1;linarith)
  have hF : ‖lowFrequencyAmplitudeF r‖≤2 := by
    have hd : 1/‖r‖≤1 := (div_le_iff₀ hrp).mpr (by linarith)
    exact (norm_sub_le (1:ℂ) (1/r)).trans (by simpa only [norm_one,norm_div] using (show 1+1/‖r‖≤2 by linarith))
  have hRb : ‖lowFrequencyAmplitudeSheetPerturbation ell 0 Z‖≤Q/‖r‖^3 := by
    simp only [lowFrequencyAmplitudeSheetPerturbation,zero_mul,norm_mul,norm_div,norm_pow]
    change ‖lowFrequencyAmplitudeF r‖/‖r‖^3*‖lowFrequencyAmplitudeResidualRatio ell 0‖≤_
    calc
      _ ≤ (2/‖r‖^3)*‖lowFrequencyAmplitudeResidualRatio ell 0‖ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hF (by positivity)) (norm_nonneg _)
      _ = _ := by ring
  refine ⟨hr1,by linarith,hHb.trans ?_,hVb.trans ?_,hRb.trans ?_⟩
  · dsimp [B];linarith
  · dsimp [B];linarith
  · apply div_le_div_of_nonneg_right _ (by positivity)
    dsimp [B];linarith

end RWZ
