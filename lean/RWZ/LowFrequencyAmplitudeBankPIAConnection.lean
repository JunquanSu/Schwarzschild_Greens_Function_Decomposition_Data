import RWZ.LowFrequencyAmplitudeBankSplit

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

/-- Actual reflected PIA component in the frozen global right basis.
The reflection coefficient is the actual Cramer W quotient from v13. -/
noncomputable def lowFrequencyAmplitudeOriginPIAReflectedDensity (p : Parity) (ell : ℕ)
    (hell : 2≤ell) (ν T X Y : ℝ) : ℂ :=
  Complex.exp ((ν:ℂ)*(T:ℂ))*
    (lowFrequencyAmplitudeOriginRightReflected p ell hell 1 (ν:ℂ) X Y-
      lowFrequencyAmplitudeOriginRightReflected p ell hell (-1) (ν:ℂ) X Y)/
        (2*(Real.pi:ℂ)*Complex.I)

theorem low_frequency_amplitude_actual_PIA_full_common (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {ν : ℝ} (hν : 0<ν) (X Y : ℝ) :
    ContinuedUP.green p ell hell 1 (ν:ℂ) X Y=
      ContinuedUP.green p ell hell (-1) (ν:ℂ) X Y := by
  have hn : (ν:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hν.ne'
  have hd (σ : ℝ) : 0≤(damping (ν:ℂ) σ).re := by simp [damping,speed,Complex.mul_re]
  rw [ContinuedUP.green_closed_eq p ell hell (Or.inl rfl) hν.le hn (hd 1) X Y,
    ContinuedUP.green_closed_eq p ell hell (Or.inr rfl) hν.le hn (hd (-1)) X Y]

theorem low_frequency_amplitude_actual_PIA_positive_split (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {ν σ : ℝ} (hν : 0<ν) (hσ : σ=1 ∨ σ= -1) (X Y : ℝ) :
    ContinuedUP.green p ell hell σ (ν:ℂ) X Y=
      lowFrequencyAmplitudeOriginRightDirect p ell σ (ν:ℂ) X Y+
        lowFrequencyAmplitudeOriginRightReflected p ell hell σ (ν:ℂ) X Y := by
  have hn : (ν:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hν.ne'
  have hd : 0≤(damping (ν:ℂ) σ).re := by simp [damping,speed,Complex.mul_re]
  exact low_frequency_amplitude_origin_actual_right_split p ell hell hσ hn hd
    (ContinuedUP.fullW_closed_nonzero p ell hell hσ hν.le hn hd) X Y

/-- Exact physical cancellation at each frequency, with no assumed
qN coefficient, component limit or full-W safeguard. -/
theorem low_frequency_amplitude_actual_PIA_reflected_jump (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {ν : ℝ} (hν : 0<ν) (T X Y : ℝ) :
    lowFrequencyAmplitudeOriginPIAReflectedDensity p ell hell ν T X Y=
      -lowFrequencyAmplitudeOriginPIADensity p ell ν T X Y := by
  have hp := low_frequency_amplitude_actual_PIA_positive_split p ell hell hν (Or.inl rfl) X Y
  have hm := low_frequency_amplitude_actual_PIA_positive_split p ell hell hν (Or.inr rfl) X Y
  have he := low_frequency_amplitude_actual_PIA_full_common p ell hell hν X Y
  have hj : lowFrequencyAmplitudeOriginRightReflected p ell hell 1 (ν:ℂ) X Y-
      lowFrequencyAmplitudeOriginRightReflected p ell hell (-1) (ν:ℂ) X Y=
      -(lowFrequencyAmplitudeOriginRightDirect p ell 1 (ν:ℂ) X Y-
        lowFrequencyAmplitudeOriginRightDirect p ell (-1) (ν:ℂ) X Y) := by
    linear_combination -hp+hm+he
  simp only [lowFrequencyAmplitudeOriginPIAReflectedDensity,lowFrequencyAmplitudeOriginPIADensity,hj]
  ring

end RWZ
