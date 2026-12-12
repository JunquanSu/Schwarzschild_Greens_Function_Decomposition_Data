import RWZ.LowFrequencyAmplitudeNormalization

namespace RWZ
open Set Filter ExteriorJost
open scoped Topology

/-- Literal zero-profile TWO ordinary rows at EVERY positive real proof
anchor. This is derived from the SAME actual family and frozen v6 absolute
limit; it is not a premise that supplies the sought complex static field. -/
theorem low_frequency_amplitude_normalization_complex_profile_anchor (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    (lowFrequencyAmplitudeVerticalZeroProfile ell A σ 0,lowFrequencyAmplitudeVerticalZeroFirst ell A σ 0)=
      lowFrequencyActualUPConstant ell • lowFrequencyActualStaticUPState .axial ell A := by
  have h := low_frequency_amplitude_actual_vertical_rows_profile_limit ell hell hσ
    (A:=A) (hA:=hA) (t:=0) (by norm_num)
  have ha : Tendsto (fun ν : ℝ => (-(ν:ℂ))^ell • ContinuedUP.state .axial ell σ (-(ν:ℂ)) A)
      (𝓝[>] 0) (𝓝 (lowFrequencyAmplitudeVerticalZeroProfile ell A σ 0,lowFrequencyAmplitudeVerticalZeroFirst ell A σ 0)) := by
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with ν hν
    change 0<ν at hν
    have hn : -(ν:ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hν.ne')
    have hd : 0≤(damping (-(ν:ℂ)) σ).re := by simp [damping,speed,Complex.mul_re]
    rw [ContinuedUP.state_eq_spatial .axial ell hell hσ hn hd hA]
    simp only [Prod.smul_mk,smul_eq_mul,RightJost.value,RightJost.first,exteriorRayPoint,
      zero_mul,mul_zero,Complex.ofReal_zero,add_zero]
  exact tendsto_nhds_unique ha (low_frequency_amplitude_actual_nia_state_limit .axial ell hell hσ A)

theorem low_frequency_amplitude_normalization_complex_state_anchor (ell : ℕ) (hell : 2≤ell)
    {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    (lowFrequencyAmplitudeNormalizationY ell A σ 0,lowFrequencyAmplitudeNormalizationJ ell A σ 0)=
      lowFrequencyActualUPConstant ell • lowFrequencyActualStaticUPState .axial ell A := by
  have hp := low_frequency_amplitude_normalization_profile_rows ell hell hA hσ (t:=0) (by norm_num)
  rw [hp.1,hp.2]
  exact low_frequency_amplitude_normalization_complex_profile_anchor ell hell hA hσ

end RWZ
