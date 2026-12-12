import RWZ.LowFrequencyActualUP
import RWZ.NIADensityDomain

namespace RWZ
open Set Filter GreenKernel
open scoped Topology

/-- The actual NIA horizon state has no normalization pole in this interval. -/
theorem low_frequency_actual_nia_nonresonant {ν : ℝ} (hν : ν < 1/4) :
    HorizonNonresonant (-(ν:ℂ)) := by
  apply GreenKernel.ClosedContinuation.strip_nonresonant
  simp only [Complex.neg_re,Complex.ofReal_re]
  linarith

/-- Genuine negative-frequency approach of the actual incoming state. -/
theorem low_frequency_actual_nia_horizon_limit (p : Parity) (ell : ℕ)
    (hell : 2 ≤ ell) (X : ℝ) :
    Tendsto (fun ν : ℝ =>
      ((ContinuedUP.incoming p ell hell (-(ν:ℂ))).value X,
        deriv (ContinuedUP.incoming p ell hell (-(ν:ℂ))).value X)) (𝓝 0)
      (𝓝 ((staticInfinityHorizon p ell X:ℂ),
        ((deriv (staticInfinityHorizon p ell) X:ℝ):ℂ))) := by
  have ht : Tendsto (fun ν : ℝ => -(ν:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero,neg_zero] using (Complex.continuous_ofReal.tendsto (0:ℝ)).neg
  have h := (low_frequency_actual_horizon_static_limit p ell hell X).comp ht
  have he : horizonUpperModesExpansion p ell hell = staticInfinityExpansion p ell hell := by
    cases p <;> rfl
  simpa only [ContinuedUP.incoming,classicalOfState,he] using h

/-- Exact branch jump for the ACTUAL rescaled matching residual, both rows.
The signed factor (-nu)^ell is retained; neither q nor UP is replaced by a model. -/
theorem low_frequency_actual_up_error_branch (p : Parity) (ell : ℕ)
    (hell : 2 ≤ ell) {ν : ℝ} (hν : 0 < ν) (X : ℝ) :
    lowFrequencyActualUPError p ell 1 (-(ν:ℂ)) X -
      lowFrequencyActualUPError p ell (-1) (-(ν:ℂ)) X =
      (-(ν:ℂ))^ell • ((Complex.I*(niaStrengthReal p ell ν:ℂ)) •
        ContinuedUP.state p ell 1 (ν:ℂ) X) := by
  have h := nia_density_up_discontinuity p ell hell hν X
  have hs : ContinuedUP.state p ell 1 (-(ν:ℂ)) X -
      ContinuedUP.state p ell (-1) (-(ν:ℂ)) X =
      (Complex.I*(niaStrengthReal p ell ν:ℂ)) • ContinuedUP.state p ell 1 (ν:ℂ) X := by
    exact Prod.ext h.1 h.2
  calc
    _ = (-(ν:ℂ))^ell • (ContinuedUP.state p ell 1 (-(ν:ℂ)) X -
        ContinuedUP.state p ell (-1) (-(ν:ℂ)) X) := by
      simp only [lowFrequencyActualUPError,smul_sub]
      abel
    _ = _ := by rw [hs]

/-- Actual parity multiplier is regular at zero. This proves no RW strength
coefficient: the still unknown actual qRW is not divided out or assumed. -/
theorem low_frequency_actual_branch_parity_factor (ell : ℕ) (hell : 2 ≤ ell) :
    Tendsto (fun ν : ℝ => (darbouxGamma (multipoleL ell)-ν)/
      (darbouxGamma (multipoleL ell)+ν)) (𝓝 0) (𝓝 1) := by
  have hg := (static_polar_gamma_positive (multipole_L_bound ell hell)).ne'
  simpa only [sub_zero,add_zero,div_self hg] using
    ((tendsto_const_nhds (x:=darbouxGamma (multipoleL ell))).sub
      (tendsto_id : Tendsto (fun ν : ℝ => ν) (𝓝 0) (𝓝 0))).div
      ((tendsto_const_nhds (x:=darbouxGamma (multipoleL ell))).add
        (tendsto_id : Tendsto (fun ν : ℝ => ν) (𝓝 0) (𝓝 0)))
      (by simpa using hg)

end RWZ
