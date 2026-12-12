import RWZ.LowFrequencyAmplitudeBankZeroContourFarDensity
import RWZ.LowFrequencyAmplitudeBankZeroContourSeed

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

theorem low_frequency_amplitude_zero_contour_coordinate_bound (ell : ℕ) (hell : 2≤ell)
    {a : ℂ} (ha : 0<a.re) {δ : ℝ} (hδ : 0<δ) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g {Z:ℂ | 0<Z.re})
    (hb : ∃ R D : ℝ,0<R ∧ 0<D ∧ ∀ Z : ℂ,δ≤Z.re → R≤‖Z‖ →
      ‖g Z‖≤D*lowFrequencyAmplitudeZeroContourLogWeight Z) :
    ∃ R C : ℝ,4<R ∧ 0<C ∧ ∀ Z : ℂ,δ≤Z.re → R≤‖Z‖ →
      ‖lowFrequencyAmplitudeZeroContourDensity ell a g Z‖≤
        C*lowFrequencyAmplitudeZeroContourLogWeight Z/‖Z‖^2 := by
  obtain ⟨R,C,hR,hC,hbound⟩ := low_frequency_amplitude_zero_contour_far_density ell hell ha
  obtain ⟨B,hB,hseed⟩ := low_frequency_amplitude_zero_contour_seed_strip hδ hg hb
  refine ⟨R,C*B,hR,by positivity,fun Z hZ hn => ?_⟩
  exact (hbound g Z (hδ.trans_le hZ) hn).trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hseed Z hZ) hC.le) (by positivity)).trans_eq (by ring))

end RWZ
