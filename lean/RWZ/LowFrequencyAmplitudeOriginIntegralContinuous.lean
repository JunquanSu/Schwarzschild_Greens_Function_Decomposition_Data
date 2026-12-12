import RWZ.LowFrequencyAmplitudeOriginIntegralWindow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace RWZ
open Set Filter ExteriorJost MeasureTheory
open scoped Topology

theorem low_frequency_amplitude_origin_integrand_continuousAt (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) {ν : ℝ} (hν : 0 < ν) (hνq : ν < (1/4:ℝ))
    (hp : ContinuedUP.fullW p ell hell 1 (-(ν:ℂ)) ≠ 0)
    (hm : ContinuedUP.fullW p ell hell (-1) (-(ν:ℂ)) ≠ 0) :
    ContinuousAt (lowFrequencyAmplitudeOriginIntegrand p ell hell T X Y) ν := by
  exact (show ContinuousAt (fun μ : ℝ => Complex.exp (-(μ:ℂ)*(T:ℂ))) ν by fun_prop).mul
    ((low_frequency_amplitude_origin_integral_green_continuousAt p ell hell (Or.inl rfl) hν hνq hp X Y).sub
      (low_frequency_amplitude_origin_integral_green_continuousAt p ell hell (Or.inr rfl) hν hνq hm X Y))

theorem low_frequency_amplitude_origin_zero_integrand_continuousAt (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) {ν : ℝ} (hν : 0 < ν) (hνq : ν < (1/4:ℝ))
    (hp : ContinuedUP.fullW p ell hell 1 (-(ν:ℂ)) ≠ 0)
    (hm : ContinuedUP.fullW p ell hell (-1) (-(ν:ℂ)) ≠ 0) :
    ContinuousAt (lowFrequencyAmplitudeOriginZeroIntegrand p ell hell T X Y) ν := by
  have h := low_frequency_amplitude_origin_integrand_continuousAt p ell hell T X Y hν hνq hp hm
  change Tendsto _ (𝓝 ν) _
  rw [low_frequency_amplitude_origin_zero_integrand_eq p ell hell T X Y hν.ne']
  apply h.congr'
  filter_upwards [eventually_ne_nhds hν.ne'] with μ hμ
  exact (low_frequency_amplitude_origin_zero_integrand_eq p ell hell T X Y hμ).symm

theorem low_frequency_amplitude_origin_zero_integrand_continuousWithinAt_zero (p : Parity) (ell : ℕ)
    (hell : 2 ≤ ell) (T X Y ε : ℝ) :
    ContinuousWithinAt (lowFrequencyAmplitudeOriginZeroIntegrand p ell hell T X Y) (Icc 0 ε) 0 := by
  classical
  rw [lowFrequencyAmplitudeOriginZeroIntegrand,continuousWithinAt_update_same]
  apply (low_frequency_amplitude_actual_origin_integrand_zero_limit p ell hell T X Y).mono_left
  apply nhdsWithin_mono
  intro ν hν
  exact lt_of_le_of_ne hν.1.1 (Ne.symm (show ν ≠ 0 by simpa only [mem_singleton_iff] using hν.2))

/-- No frequency-continuity, W-nonvanishing, or integrability hypothesis is
supplied by the physical caller. The window is chosen from actual v5 limits
and the nonzero-frequency analytic germs. This is an axis result only. -/
theorem low_frequency_amplitude_actual_origin_continuous_window (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (T X Y : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ε < (1/4:ℝ) ∧
      ContinuousOn (lowFrequencyAmplitudeOriginZeroIntegrand p ell hell T X Y) (Icc 0 ε) ∧
      (∀ ν ∈ Icc 0 ε, ‖lowFrequencyAmplitudeOriginZeroIntegrand p ell hell T X Y ν‖ ≤
        (2*(‖staticInfinityGreen p ell hell X Y‖+1))*Real.exp (|T| * ε)) ∧
      (∀ ν ∈ Ioc 0 ε, ContinuedUP.fullW p ell hell 1 (-(ν:ℂ)) ≠ 0 ∧
        ContinuedUP.fullW p ell hell (-1) (-(ν:ℂ)) ≠ 0) := by
  obtain ⟨ε,hε,hεq,hw⟩ := low_frequency_amplitude_actual_origin_integral_window p ell hell X Y
  refine ⟨ε,hε,hεq,?_,?_,?_⟩
  · intro ν hν
    by_cases h0 : ν=0
    · subst ν
      exact low_frequency_amplitude_origin_zero_integrand_continuousWithinAt_zero p ell hell T X Y ε
    · have hv : 0 < ν := lt_of_le_of_ne hν.1 (Ne.symm h0)
      exact (low_frequency_amplitude_origin_zero_integrand_continuousAt p ell hell T X Y hv
        (hν.2.trans_lt hεq) (hw ν hv hν.2).1 (hw ν hv hν.2).2.1).continuousWithinAt
  · intro ν hν
    by_cases h0 : ν=0
    · subst ν
      rw [low_frequency_amplitude_origin_zero_integrand_zero,norm_zero]
      positivity
    · rw [low_frequency_amplitude_origin_zero_integrand_eq p ell hell T X Y h0]
      have hv : 0 < ν := lt_of_le_of_ne hν.1 (Ne.symm h0)
      exact low_frequency_amplitude_origin_integrand_bound p ell hell T X Y hν.1 hν.2
        (hw ν hv hν.2).2.2.1 (hw ν hv hν.2).2.2.2
  · intro ν hν
    exact ⟨(hw ν hν.1 hν.2).1,(hw ν hν.1 hν.2).2.1⟩

end RWZ
