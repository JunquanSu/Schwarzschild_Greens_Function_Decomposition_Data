import RWZ.LowFrequencyAmplitudeBankFactor
import RWZ.LowFrequencyBranchFirstPhysicalParity

namespace RWZ
open Set Filter
open scoped Topology

noncomputable def lowFrequencyAmplitudePIAOriginMagnitude (p : Parity) (ell : ℕ) (X Y : ℝ) : ℝ :=
  (Nat.doubleFactorial (2*ell-1):ℝ)^2*staticInfinityMode p ell X*staticInfinityMode p ell Y/2

noncomputable def lowFrequencyAmplitudeNIAOriginMagnitude (p : Parity) (ell : ℕ) (X Y : ℝ) : ℝ :=
  2*staticInfinityHorizon p ell X*staticInfinityHorizon p ell Y/
    ((Nat.doubleFactorial (2*ell-1):ℝ)^2*staticInfinityNormalization ell^2)

noncomputable def lowFrequencyAmplitudePIAOriginCoefficient (p : Parity) (ell : ℕ) (X Y : ℝ) : ℂ :=
  (((-1:ℝ)^ell*lowFrequencyAmplitudePIAOriginMagnitude p ell X Y:ℝ):ℂ)

noncomputable def lowFrequencyAmplitudeNIAOriginCoefficient (p : Parity) (ell : ℕ) (X Y : ℝ) : ℂ :=
  (((-1:ℝ)^ell*lowFrequencyAmplitudeNIAOriginMagnitude p ell X Y:ℝ):ℂ)

/-- Actual nonzero leading coefficients at EVERY finite physical
source/observer, derived from the canonical static modes and fixed
double-factorial normalization. No desired coefficient/nonzero premise. -/
theorem low_frequency_amplitude_density_origin_magnitudes_positive (p : Parity) (ell : ℕ)
    (hell : 2≤ell) (X Y : ℝ) :
    0<lowFrequencyAmplitudePIAOriginMagnitude p ell X Y ∧
      0<lowFrequencyAmplitudeNIAOriginMagnitude p ell X Y := by
  have hC : 0<(Nat.doubleFactorial (2*ell-1):ℝ) := by exact_mod_cast Nat.doubleFactorial_pos (2*ell-1)
  have hK := static_infinity_normalization_positive ell
  have hvX := low_frequency_amplitude_factor_static_UP_positive p ell hell X
  have hvY := low_frequency_amplitude_factor_static_UP_positive p ell hell Y
  have hhX := low_frequency_amplitude_factor_static_horizon_positive p ell hell X
  have hhY := low_frequency_amplitude_factor_static_horizon_positive p ell hell Y
  constructor <;> dsimp [lowFrequencyAmplitudePIAOriginMagnitude,lowFrequencyAmplitudeNIAOriginMagnitude] <;> positivity

theorem low_frequency_amplitude_density_origin_coefficients_nonzero (p : Parity) (ell : ℕ)
    (hell : 2≤ell) (X Y : ℝ) :
    lowFrequencyAmplitudePIAOriginCoefficient p ell X Y≠0 ∧
      lowFrequencyAmplitudeNIAOriginCoefficient p ell X Y≠0 := by
  have hp := low_frequency_amplitude_density_origin_magnitudes_positive p ell hell X Y
  have hs : (-1:ℝ)^ell≠0 := pow_ne_zero _ (by norm_num)
  exact ⟨Complex.ofReal_ne_zero.mpr (mul_ne_zero hs hp.1.ne'),
    Complex.ofReal_ne_zero.mpr (mul_ne_zero hs hp.2.ne')⟩

theorem low_frequency_amplitude_density_origin_coefficient_norms (p : Parity) (ell : ℕ)
    (hell : 2≤ell) (X Y : ℝ) :
    ‖lowFrequencyAmplitudePIAOriginCoefficient p ell X Y‖=lowFrequencyAmplitudePIAOriginMagnitude p ell X Y ∧
      ‖lowFrequencyAmplitudeNIAOriginCoefficient p ell X Y‖=lowFrequencyAmplitudeNIAOriginMagnitude p ell X Y := by
  have hp := low_frequency_amplitude_density_origin_magnitudes_positive p ell hell X Y
  constructor <;> simp only [lowFrequencyAmplitudePIAOriginCoefficient,lowFrequencyAmplitudeNIAOriginCoefficient,
    Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  · exact abs_of_pos hp.1
  · exact abs_of_pos hp.2

theorem low_frequency_amplitude_PIA_origin_coefficient_signed (p : Parity) (ell : ℕ) (X Y : ℝ) :
    (-1:ℂ)^ell*lowFrequencyAmplitudePIAOriginCoefficient p ell X Y=
      (lowFrequencyAmplitudePIAOriginMagnitude p ell X Y:ℂ) := by
  have hs : (-1:ℝ)^ell*(-1:ℝ)^ell=1 := by rw [←mul_pow];norm_num
  have hc : (-1:ℂ)^ell=(((-1:ℝ)^ell:ℝ):ℂ) := by push_cast;rfl
  rw [hc,lowFrequencyAmplitudePIAOriginCoefficient,←Complex.ofReal_mul]
  congr 1
  rw [←mul_assoc,hs,one_mul]

end RWZ
