import RWZ.LowFrequencyAmplitudeNormalizationHorizon

namespace RWZ
open Set Filter
open scoped Topology

/-- Actual absolute scaled-UP amplitude on BOTH physical NIA banks, RW/Z,
all integer ell>=2 and every finite real X. The coefficient is FIXED by
two independent actual Wronskians, the true zero Volterra unit and the
derived sharp flux tail. No matching/normalization/error premise occurs. -/
theorem low_frequency_amplitude_actual_nia_state_limit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X : ℝ) :
    Tendsto (fun ν : ℝ => (-(ν:ℂ))^ell • ContinuedUP.state p ell σ (-(ν:ℂ)) X) (𝓝[>] 0)
      (𝓝 (lowFrequencyActualUPConstant ell • lowFrequencyActualStaticUPState p ell X)) := by
  obtain ⟨C,hC,hstate⟩ := low_frequency_amplitude_actual_origin_parity_states ell hell hσ
  have ha := low_frequency_amplitude_actual_origin_anchor_limit ell hell hσ
  have hanchor := tendsto_nhds_unique ha (hstate .axial 1)
  have hw := low_frequency_amplitude_normalization_actual_anchor_W ell hell hσ
  rw [hanchor] at hw
  change (staticInfinityHorizon .axial ell 1:ℂ)*(C*((deriv (staticInfinityMode .axial ell) 1:ℝ):ℂ))-
      (C*(staticInfinityMode .axial ell 1:ℂ))*((deriv (staticInfinityHorizon .axial ell) 1:ℝ):ℂ)=
        -(staticInfinityNormalization ell:ℂ)*lowFrequencyActualUPConstant ell at hw
  have hs := congrArg (fun x : ℝ => (x:ℂ)) (static_infinity_actual_wronskian .axial ell hell 1)
  push_cast at hs
  have he : -(staticInfinityNormalization ell:ℂ)*C =
      -(staticInfinityNormalization ell:ℂ)*lowFrequencyActualUPConstant ell := by
    linear_combination hw-C*hs
  have hK : -(staticInfinityNormalization ell:ℂ) ≠ 0 :=
    neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (static_infinity_normalization_positive ell).ne')
  have hCeq := mul_left_cancel₀ hK he
  simpa only [hCeq] using hstate p X

/-- Both ordinary spatial rows; no ray-tangent derivative is substituted.
This is an actual lateral LEADING limit, not a common first-order branch
remainder or the sharp qN/origin-power theorem. -/
theorem low_frequency_amplitude_actual_nia_rows_limit (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X : ℝ) :
    Tendsto (fun ν : ℝ => ((-(ν:ℂ))^ell*ContinuedUP.value p ell σ (-(ν:ℂ)) X,
      (-(ν:ℂ))^ell*deriv (ContinuedUP.value p ell σ (-(ν:ℂ))) X)) (𝓝[>] 0)
      (𝓝 (lowFrequencyActualUPConstant ell*(staticInfinityMode p ell X:ℂ),
        lowFrequencyActualUPConstant ell*((deriv (staticInfinityMode p ell) X:ℝ):ℂ))) := by
  simpa only [lowFrequencyActualStaticUPState,ContinuedUP.value_derivative p ell hell,
    Prod.smul_mk,smul_eq_mul] using low_frequency_amplitude_actual_nia_state_limit p ell hell hσ X

end RWZ
