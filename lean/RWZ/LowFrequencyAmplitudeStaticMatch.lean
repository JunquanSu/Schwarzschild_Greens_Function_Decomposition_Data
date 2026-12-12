import RWZ.LowFrequencyAmplitudeProfile
import RWZ.LowFrequencyActualProjective

namespace RWZ
open Set Filter
open scoped Topology

theorem low_frequency_amplitude_profile_ratio (ell : ℕ) (hell : 2 ≤ ell)
    {X A : ℝ} (hX : 0 ≤ X) (hA : 0 ≤ A)
    (hPA : lowFrequencyAmplitudeZeroProfile ell A ≠ 0)
    (hvA : (staticInfinityMode .axial ell A:ℂ) ≠ 0) :
    lowFrequencyAmplitudeZeroProfile ell X/lowFrequencyAmplitudeZeroProfile ell A =
      (staticInfinityMode .axial ell X:ℂ)/(staticInfinityMode .axial ell A:ℂ) := by
  have hs := (low_frequency_amplitude_actual_positive_profile ell hell hX).div
    (low_frequency_amplitude_actual_positive_profile ell hell hA) hPA
  have hK : (staticInfinityNormalization ell:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (static_infinity_normalization_positive ell).ne'
  have hqA : -((staticInfinityMode .axial ell A/staticInfinityNormalization ell:ℝ):ℂ) ≠ 0 := by
    push_cast
    exact neg_ne_zero.mpr (div_ne_zero hvA hK)
  have hq := (low_frequency_actual_up_quotient_limit .axial ell hell (σ:=1) (Or.inl rfl) X).div
    (low_frequency_actual_up_quotient_limit .axial ell hell (σ:=1) (Or.inl rfl) A) hqA
  have hqv : (-((staticInfinityMode .axial ell X/staticInfinityNormalization ell:ℝ):ℂ))/
      (-((staticInfinityMode .axial ell A/staticInfinityNormalization ell:ℝ):ℂ)) =
      (staticInfinityMode .axial ell X:ℂ)/(staticInfinityMode .axial ell A:ℂ) := by
    push_cast
    field_simp [hK,hvA]
    <;> ring
  rw [hqv] at hq
  have he : (fun s : ℝ => ((s:ℂ)^ell*ContinuedUP.value .axial ell 1 (s:ℂ) X)/
      ((s:ℂ)^ell*ContinuedUP.value .axial ell 1 (s:ℂ) A)) =ᶠ[𝓝[>] (0:ℝ)]
      (fun s : ℝ => (ContinuedUP.value .axial ell 1 (s:ℂ) X/ContinuedUP.fullW .axial ell hell 1 (s:ℂ))/
        (ContinuedUP.value .axial ell 1 (s:ℂ) A/ContinuedUP.fullW .axial ell hell 1 (s:ℂ))) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hn : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hd : 0 ≤ (ExteriorJost.damping (s:ℂ) 1).re := by
      simp [ExteriorJost.damping,ExteriorJost.speed,Complex.mul_re]
    have hw := ContinuedUP.fullW_closed_nonzero .axial ell hell (σ:=1) (s:=(s:ℂ)) (Or.inl rfl)
      (by simpa using hs.le) hn hd
    by_cases hu : ContinuedUP.value .axial ell 1 (s:ℂ) A = 0
    · simp [hu]
    · field_simp [pow_ne_zero ell hn,hw,hu]
      <;> ring
  exact tendsto_nhds_unique (hs.congr' he) hq

/-- Actual zero profile identified with the established static mode. The
constant comes from the constructed spatial unit and exact spherical
coefficient; no desired amplitude is an input. -/
theorem low_frequency_amplitude_profile_static (ell : ℕ) (hell : 2 ≤ ell)
    {X : ℝ} (hX : 0 ≤ X) :
    lowFrequencyAmplitudeZeroProfile ell X =
      lowFrequencyActualUPConstant ell*(staticInfinityMode .axial ell X:ℂ) := by
  have hV := (static_infinity_actual_mode_normalized .axial ell hell).ofReal
  have hVne : ∀ᶠ A : ℝ in atTop, (staticInfinityMode .axial ell A:ℂ) ≠ 0 := by
    filter_upwards [hV.eventually_ne (by norm_num : (1:ℂ) ≠ 0)] with A hA
    intro he
    simp only [Complex.ofReal_mul,he,mul_zero] at hA
    exact hA rfl
  have hAnchor : ∀ᶠ A : ℝ in atTop, 0 ≤ A ∧ lowFrequencyAmplitudeZeroProfile ell A ≠ 0 ∧
      (staticInfinityMode .axial ell A:ℂ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (0:ℝ),low_frequency_amplitude_profile_eventually_ne_zero ell,hVne]
      with A hA hPA hvA
    exact ⟨hA,hPA,hvA⟩
  obtain ⟨A,hA,hPA,hvA⟩ := hAnchor.exists
  let C := lowFrequencyAmplitudeZeroProfile ell A/(staticInfinityMode .axial ell A:ℂ)
  have hrel (Y : ℝ) (hY : 0 ≤ Y) : lowFrequencyAmplitudeZeroProfile ell Y = C*(staticInfinityMode .axial ell Y:ℂ) := by
    have hr := low_frequency_amplitude_profile_ratio ell hell hY hA hPA hvA
    have hx := (div_eq_div_iff hPA hvA).mp hr
    dsimp [C]
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hvA).mpr
    simpa only [mul_comm] using hx
  have hn := low_frequency_amplitude_profile_normalized ell
  have hc : Tendsto (fun Y => C*((exteriorRho Y:ℂ)^ell*(staticInfinityMode .axial ell Y:ℂ))) atTop (𝓝 C) := by
    simpa only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_one,mul_one] using hV.const_mul C
  have he : (fun Y => (exteriorRho Y:ℂ)^ell*lowFrequencyAmplitudeZeroProfile ell Y) =ᶠ[atTop]
      (fun Y => C*((exteriorRho Y:ℂ)^ell*(staticInfinityMode .axial ell Y:ℂ))) := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with Y hY
    rw [hrel Y hY]
    ring
  have hC := tendsto_nhds_unique (hn.congr' he) hc
  rw [hrel X hX,←hC]

theorem low_frequency_amplitude_actual_rw_value_limit (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {X : ℝ} (hX : 0 ≤ X) :
    Tendsto (fun a : LowFrequencyAmplitudeCone ell => a.val^ell*ContinuedUP.value .axial ell σ a.val X)
      (𝓝[{a : LowFrequencyAmplitudeCone ell | a.val ≠ 0 ∧ 0 ≤ (ExteriorJost.damping a.val σ).re}]
        (lowFrequencyAmplitudeConeZero ell))
      (𝓝 (lowFrequencyActualUPConstant ell*(staticInfinityMode .axial ell X:ℂ))) := by
  have h := low_frequency_amplitude_actual_profile_limit ell hell hσ hX
  rwa [low_frequency_amplitude_profile_static ell hell hX] at h

end RWZ
