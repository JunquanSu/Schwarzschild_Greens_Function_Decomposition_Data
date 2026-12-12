import RWZ.LowFrequencyAmplitudeBankResolventLog
import RWZ.LowFrequencyAmplitudeNormalizationComplex

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

/-- Actual zero-RW propagation Green kernel, not the source-normalized
full resolvent quotient. Its ordinary second-argument diagonal derivative
is +1 and first-argument terminal derivative is -1. -/
noncomputable def lowFrequencyAmplitudeZeroResponseGreen (ell : ℕ) (Z W : ℂ) : ℂ :=
  (StaticHorizonComplex.value ell Z*StaticInfinityComplex.value ell W-
    StaticInfinityComplex.value ell Z*StaticHorizonComplex.value ell W)/
      (-(staticInfinityNormalization ell:ℂ))

noncomputable def lowFrequencyAmplitudeZeroResponseGreenFirst (ell : ℕ) (Z W : ℂ) : ℂ :=
  (StaticHorizonComplex.first ell Z*StaticInfinityComplex.value ell W-
    StaticInfinityComplex.first ell Z*StaticHorizonComplex.value ell W)/
      (-(staticInfinityNormalization ell:ℂ))

noncomputable def lowFrequencyAmplitudeZeroResponseGreenSecond (ell : ℕ) (Z W : ℂ) : ℂ :=
  (StaticHorizonComplex.value ell Z*StaticInfinityComplex.first ell W-
    StaticInfinityComplex.value ell Z*StaticHorizonComplex.first ell W)/
      (-(staticInfinityNormalization ell:ℂ))

theorem low_frequency_amplitude_zero_response_green_rows (ell : ℕ) (hell : 2≤ell)
    {Z : ℂ} (hZ : 0<Z.re) (W : ℂ) :
    HasDerivAt (fun z => lowFrequencyAmplitudeZeroResponseGreen ell z W)
      (lowFrequencyAmplitudeZeroResponseGreenFirst ell Z W) Z ∧
    HasDerivAt (fun z => lowFrequencyAmplitudeZeroResponseGreenFirst ell z W)
      (exteriorPotential .axial ell Z*lowFrequencyAmplitudeZeroResponseGreen ell Z W) Z := by
  refine ⟨?_,?_⟩
  · exact (((StaticHorizonComplex.value_hasDeriv ell (Or.inl hZ)).mul_const _).sub
      ((StaticInfinityComplex.value_hasDeriv ell hell hZ).mul_const _)).div_const _
  · apply ((((StaticHorizonComplex.first_hasDeriv ell hell (Or.inl hZ)).mul_const _).sub
      ((StaticInfinityComplex.first_hasDeriv ell hell hZ).mul_const _)).div_const _).congr_deriv
    dsimp [lowFrequencyAmplitudeZeroResponseGreen]
    ring

theorem low_frequency_amplitude_zero_response_green_second_deriv (ell : ℕ) (hell : 2≤ell)
    (Z : ℂ) {W : ℂ} (hW : 0<W.re) :
    HasDerivAt (lowFrequencyAmplitudeZeroResponseGreen ell Z)
      (lowFrequencyAmplitudeZeroResponseGreenSecond ell Z W) W :=
  ((((StaticInfinityComplex.value_hasDeriv ell hell hW).const_mul _).sub
    ((StaticHorizonComplex.value_hasDeriv ell (Or.inl hW)).const_mul _))).div_const _

theorem low_frequency_amplitude_zero_response_green_diagonal (ell : ℕ) (Z : ℂ) :
    lowFrequencyAmplitudeZeroResponseGreen ell Z Z=0 := by
  unfold lowFrequencyAmplitudeZeroResponseGreen
  rw [show StaticHorizonComplex.value ell Z*StaticInfinityComplex.value ell Z-
    StaticInfinityComplex.value ell Z*StaticHorizonComplex.value ell Z=0 by ring,zero_div]

theorem low_frequency_amplitude_zero_response_green_terminal_first (ell : ℕ) (hell : 2≤ell)
    {Z : ℂ} (hZ : 0<Z.re) : lowFrequencyAmplitudeZeroResponseGreenFirst ell Z Z= -1 := by
  have hw := StaticInfinityComplex.actual_wronskian ell hell hZ
  have hn : -(staticInfinityNormalization ell:ℂ)≠0 := neg_ne_zero.mpr
    (Complex.ofReal_ne_zero.mpr (static_infinity_normalization_positive ell).ne')
  apply (div_eq_iff hn).mpr
  change StaticHorizonComplex.first ell Z*StaticInfinityComplex.value ell Z-
    StaticInfinityComplex.first ell Z*StaticHorizonComplex.value ell Z= _
  linear_combination -hw

theorem low_frequency_amplitude_zero_response_green_source_second (ell : ℕ) (hell : 2≤ell)
    {Z : ℂ} (hZ : 0<Z.re) : lowFrequencyAmplitudeZeroResponseGreenSecond ell Z Z=1 := by
  have hw := StaticInfinityComplex.actual_wronskian ell hell hZ
  have hn : -(staticInfinityNormalization ell:ℂ)≠0 := neg_ne_zero.mpr
    (Complex.ofReal_ne_zero.mpr (static_infinity_normalization_positive ell).ne')
  exact (div_eq_iff hn).mpr (by simpa only [one_mul] using hw)

end RWZ
