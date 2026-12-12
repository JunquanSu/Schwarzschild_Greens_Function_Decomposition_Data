import RWZ.LowFrequencyAmplitudeBankFactorPIA
import RWZ.LowFrequencyActualBranch

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

theorem low_frequency_amplitude_origin_NIA_factor_algebra (n : ℕ) (z E A B U V q πc : ℂ)
    (hz : z≠0) (hπ : πc≠0) (hU : U≠0) (hV : V≠0) :
    E*(2*Complex.I*z*q*A*B/(U*V))/(2*πc*Complex.I)=
      z^(2*n+2)*(q/z)*(E*A*B/(πc*((-z)^n*U)*((-z)^n*V))) := by
  have hp : (-z)^n*(-z)^n=z^n*z^n := by rw [←mul_pow,←mul_pow]; simp
  have hd : πc*((-z)^n*U)*((-z)^n*V)=πc*(z^n*z^n)*(U*V) := by
    calc
      _ = πc*((-z)^n*(-z)^n)*(U*V) := by ring
      _ = _ := by rw [hp]
  rw [hd,show z^(2*n+2)=(z^n*z^n)*z^2 by rw [pow_add,two_mul,pow_add]]
  have halg (a : ℂ) (ha : a≠0) :
      E*(2*Complex.I*z*q*A*B/(U*V))/(2*πc*Complex.I)=
        (a*a*z^2)*(q/z)*(E*A*B/(πc*(a*a)*(U*V))) := by
    calc
      _ = E*z*q*A*B/(πc*U*V) := by field_simp [hπ,hU,hV,Complex.I_ne_zero]; ring
      _ = _ := by
        have hh : (a*a*z^2)*(q/z)=(a*a)*(z*q) := by field_simp [hz]; ring
        rw [hh,←mul_div_assoc]
        have ht : (a*a*(z*q))*(E*A*B)=(a*a)*(E*z*q*A*B) := by ring
        have hb : πc*(a*a)*(U*V)=(a*a)*(πc*U*V) := by ring
        rw [ht,hb,mul_div_mul_left _ _ (mul_ne_zero ha ha)]
  exact halg (z^n) (pow_ne_zero _ hz)

noncomputable def lowFrequencyAmplitudeOriginNIADensity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (ν T X Y : ℝ) : ℂ :=
  Complex.exp (-(ν:ℂ)*(T:ℂ))*niaGreenJump p ell hell ν X Y/(2*(Real.pi:ℂ)*Complex.I)

noncomputable def lowFrequencyAmplitudeOriginNIAFactor (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (ν T X Y : ℝ) : ℂ :=
  Complex.exp (-(ν:ℂ)*(T:ℂ))*(ContinuedUP.incoming p ell hell (-(ν:ℂ))).value X*
    (ContinuedUP.incoming p ell hell (-(ν:ℂ))).value Y/
      ((Real.pi:ℂ)*((-(ν:ℂ))^ell*ContinuedUP.fullW p ell hell 1 (-(ν:ℂ)))*
        ((-(ν:ℂ))^ell*ContinuedUP.fullW p ell hell (-1) (-(ν:ℂ))))

/-- The actual complete density factors through the SAME actual real
strength qN. Horizon regularity and both denominators are discharged
automatically in a derived zero-frequency window. No strength premise. -/
theorem low_frequency_amplitude_origin_actual_NIA_factorization (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) : ∀ᶠ ν : ℝ in 𝓝[>] 0,
      lowFrequencyAmplitudeOriginNIADensity p ell hell ν T X Y=
        (ν:ℂ)^(2*ell+2)*((niaStrengthReal p ell ν:ℂ)/(ν:ℂ))*
          lowFrequencyAmplitudeOriginNIAFactor p ell hell ν T X Y := by
  have he := (low_frequency_amplitude_bank_negative_path 1).eventually
    (low_frequency_amplitude_bank_actual_fullW_eventually_ne_zero p ell hell (σ:=1) (Or.inl rfl))
  have heL := (low_frequency_amplitude_bank_negative_path (-1)).eventually
    (low_frequency_amplitude_bank_actual_fullW_eventually_ne_zero p ell hell (σ:= -1) (Or.inr rfl))
  filter_upwards [he,heL,self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ)<1/4 by norm_num)).filter_mono nhdsWithin_le_nhds] with ν hW hWL hν hνq
  change 0<ν at hν
  have hn : (ν:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hν.ne'
  have hπ : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd := nia_density_actual_discontinuity p ell hell hν (low_frequency_actual_nia_nonresonant hνq) hW X Y
  rw [lowFrequencyAmplitudeOriginNIADensity,hd]
  dsimp [lowFrequencyAmplitudeOriginNIAFactor]
  exact low_frequency_amplitude_origin_NIA_factor_algebra ell _ _ _ _ _ _ _ _ hn hπ hW hWL

theorem low_frequency_amplitude_origin_actual_NIA_factor_limit (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) :
    Tendsto (fun ν : ℝ => lowFrequencyAmplitudeOriginNIAFactor p ell hell ν T X Y) (𝓝[>] 0)
      (𝓝 ((staticInfinityHorizon p ell X:ℂ)*(staticInfinityHorizon p ell Y:ℂ)/
        ((Real.pi:ℂ)*lowFrequencyActualUPConstant ell^2*(staticInfinityNormalization ell:ℂ)^2))) := by
  have hx := ((low_frequency_actual_nia_horizon_limit p ell hell X).mono_left
    (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)).fst_nhds
  have hy := ((low_frequency_actual_nia_horizon_limit p ell hell Y).mono_left
    (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)).fst_nhds
  have hw (σ : ℝ) (hσ : σ=1 ∨ σ= -1) :=
    (low_frequency_amplitude_bank_actual_fullW_limit p ell hell hσ).comp
      (low_frequency_amplitude_bank_negative_path σ)
  have he : Tendsto (fun ν : ℝ => Complex.exp (-(ν:ℂ)*(T:ℂ))) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Complex.ofReal_zero,neg_zero,zero_mul,Complex.exp_zero] using
      ((show Continuous (fun ν : ℝ => Complex.exp (-(ν:ℂ)*(T:ℂ))) by fun_prop).tendsto 0).mono_left nhdsWithin_le_nhds
  have hC : lowFrequencyActualUPConstant ell≠0 := by
    unfold lowFrequencyActualUPConstant
    exact_mod_cast (Nat.doubleFactorial_pos (2*ell-1)).ne'
  have hK : (staticInfinityNormalization ell:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (static_infinity_normalization_positive ell).ne'
  have hπ : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hden : (Real.pi:ℂ)*(-lowFrequencyActualUPConstant ell*(staticInfinityNormalization ell:ℂ))*
      (-lowFrequencyActualUPConstant ell*(staticInfinityNormalization ell:ℂ))=
        (Real.pi:ℂ)*lowFrequencyActualUPConstant ell^2*(staticInfinityNormalization ell:ℂ)^2 := by ring
  have hd := (tendsto_const_nhds (x:=(Real.pi:ℂ))).mul (hw 1 (Or.inl rfl)) |>.mul (hw (-1) (Or.inr rfl))
  rw [hden] at hd
  have h := ((he.mul hx).mul hy).div hd (by exact mul_ne_zero (mul_ne_zero hπ (pow_ne_zero _ hC)) (pow_ne_zero _ hK))
  simpa only [lowFrequencyAmplitudeOriginNIAFactor,one_mul,Function.comp_apply] using h

end RWZ
