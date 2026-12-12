import RWZ.LowFrequencyAmplitudeBankFactorPositive
import RWZ.NIADensity

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

/-- Actual global right-basis direct split, order W[U_-(-s),U_+(s)]=-2s.
Every finite real source and observer is retained. -/
noncomputable def lowFrequencyAmplitudeOriginRightDirect (p : Parity) (ell : ℕ) (σ : ℝ)
    (s : ℂ) (X Y : ℝ) : ℂ :=
  ContinuedUP.value p ell (-σ) (-s) (min X Y)*ContinuedUP.value p ell σ s (max X Y)/(-2*s)

noncomputable def lowFrequencyAmplitudeOriginPIADensity (p : Parity) (ell : ℕ) (ν T X Y : ℝ) : ℂ :=
  Complex.exp ((ν:ℂ)*(T:ℂ))*(lowFrequencyAmplitudeOriginRightDirect p ell 1 (ν:ℂ) X Y-
    lowFrequencyAmplitudeOriginRightDirect p ell (-1) (ν:ℂ) X Y)/(2*(Real.pi:ℂ)*Complex.I)

/-- This factor contains actual positive-frequency UP, not a desired
branch coefficient or asymptotic surrogate. -/
noncomputable def lowFrequencyAmplitudeOriginPIAFactor (p : Parity) (ell : ℕ) (ν T X Y : ℝ) : ℂ :=
  Complex.exp ((ν:ℂ)*(T:ℂ))*((ν:ℂ)^ell*ContinuedUP.value p ell 1 (ν:ℂ) X)*
    ((ν:ℂ)^ell*ContinuedUP.value p ell 1 (ν:ℂ) Y)/(4*(Real.pi:ℂ))

/-- On the original positive proof coordinates this is literally the
already frozen actual right-basis direct split; the global state extends
that same family without changing the physical source or observer. -/
theorem low_frequency_amplitude_origin_right_direct_overlap (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ ν X Y : ℝ} (hσ : σ=1 ∨ σ= -1) (hν : 0<ν) (hX : 0<X) (hY : 0<Y) :
    lowFrequencyAmplitudeOriginRightDirect p ell σ (ν:ℂ) X Y=RightJost.directSplit p ell σ (ν:ℂ) X Y := by
  have hn : (ν:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hν.ne'
  have hd (s τ : ℝ) : 0≤(damping (s:ℂ) τ).re := by simp [damping,speed,Complex.mul_re]
  have hneg := ContinuedUP.value_eq_spatial p ell hell (RightJost.opposite_direction hσ)
    (neg_ne_zero.mpr hn) (by simpa only [Complex.ofReal_neg] using hd (-ν) (-σ)) (lt_min hX hY)
  have hpos := ContinuedUP.value_eq_spatial p ell hell (X:=max X Y) hσ hn (hd ν σ) (lt_max_of_lt_left hX)
  simp only [lowFrequencyAmplitudeOriginRightDirect,RightJost.directSplit,RightJost.value,hneg,hpos]

theorem low_frequency_amplitude_origin_actual_PIA_factorization (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {ν : ℝ} (hν : 0<ν) (T X Y : ℝ) :
    (ν:ℂ)^(2*ell)*lowFrequencyAmplitudeOriginPIADensity p ell ν T X Y=
      ((niaStrengthReal p ell ν:ℂ)/(ν:ℂ))*lowFrequencyAmplitudeOriginPIAFactor p ell ν T X Y := by
  have hn : (ν:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hν.ne'
  have hπ : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have he := congrFun (ContinuedUP.banks_agree_positive_axis p ell hell (s:=(ν:ℂ)) hν rfl) (max X Y)
  have hd := (nia_density_up_discontinuity p ell hell hν (min X Y)).1
  have hxy : ContinuedUP.value p ell 1 (ν:ℂ) (min X Y)*ContinuedUP.value p ell 1 (ν:ℂ) (max X Y)=
      ContinuedUP.value p ell 1 (ν:ℂ) X*ContinuedUP.value p ell 1 (ν:ℂ) Y := by
    rcases le_total X Y with h|h <;> simp [min_eq_left,min_eq_right,max_eq_left,max_eq_right,h,mul_comm]
  have hj : lowFrequencyAmplitudeOriginRightDirect p ell 1 (ν:ℂ) X Y-
      lowFrequencyAmplitudeOriginRightDirect p ell (-1) (ν:ℂ) X Y=
      Complex.I*(niaStrengthReal p ell ν:ℂ)*ContinuedUP.value p ell 1 (ν:ℂ) X*
        ContinuedUP.value p ell 1 (ν:ℂ) Y/(2*(ν:ℂ)) := by
    dsimp [lowFrequencyAmplitudeOriginRightDirect]
    simp only [neg_neg]
    rw [←he]
    calc
      _ = -(ContinuedUP.value p ell 1 (-(ν:ℂ)) (min X Y)-
          ContinuedUP.value p ell (-1) (-(ν:ℂ)) (min X Y))*
            ContinuedUP.value p ell 1 (ν:ℂ) (max X Y)/(-2*(ν:ℂ)) := by ring
      _ = (Complex.I*(niaStrengthReal p ell ν:ℂ))*
          (ContinuedUP.value p ell 1 (ν:ℂ) (min X Y)*ContinuedUP.value p ell 1 (ν:ℂ) (max X Y))/
            (2*(ν:ℂ)) := by rw [hd]; field_simp [hn]; ring
      _ = _ := by rw [hxy]; ring
  rw [lowFrequencyAmplitudeOriginPIADensity,hj]
  dsimp [lowFrequencyAmplitudeOriginPIAFactor]
  rw [show (ν:ℂ)^(2*ell)=(ν:ℂ)^ell*(ν:ℂ)^ell by rw [two_mul,pow_add]]
  field_simp [hn,hπ,Complex.I_ne_zero]
  ring

theorem low_frequency_amplitude_origin_actual_PIA_factor_limit (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) :
    Tendsto (fun ν : ℝ => lowFrequencyAmplitudeOriginPIAFactor p ell ν T X Y) (𝓝[>] 0)
      (𝓝 (lowFrequencyActualUPConstant ell^2*(staticInfinityMode p ell X:ℂ)*
        (staticInfinityMode p ell Y:ℂ)/(4*(Real.pi:ℂ)))) := by
  have hx := (low_frequency_amplitude_actual_positive_state p ell hell (σ:=1) (Or.inl rfl) X).fst_nhds
  have hy := (low_frequency_amplitude_actual_positive_state p ell hell (σ:=1) (Or.inl rfl) Y).fst_nhds
  have he : Tendsto (fun ν : ℝ => Complex.exp ((ν:ℂ)*(T:ℂ))) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Complex.ofReal_zero,zero_mul,Complex.exp_zero] using
      ((show Continuous (fun ν : ℝ => Complex.exp ((ν:ℂ)*(T:ℂ))) by fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds
  have h := ((he.mul hx).mul hy).div_const (4*(Real.pi:ℂ))
  convert h using 1
  dsimp [lowFrequencyAmplitudeOriginPIAFactor,lowFrequencyActualStaticUPState]
  ring

end RWZ
