import RWZ.LowFrequencyBranchFirstClosedTail
import RWZ.LowFrequencyBranchFirstClosedLog
import RWZ.LowFrequencyBranchFirstForcingFar

namespace RWZ.LowFrequencyBranchFirst.FreePath
open Set Filter MeasureTheory
open scoped Topology

/-- Actual E0-weighted forcing far tail, not a chosen free solution,
has the common primitive endpoint formula with an o(nu) error at the
proved matching scale. This leaves the actual near finite part and
common frequency response as separate obligations. -/
theorem actual_zero_profile_far_primitive_tendsto (ell : ℕ) (hell : 2≤ell)
    {A σ t : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) (ht : 0≤t) :
    Tendsto (fun R : ℝ => R^3*‖(∫ u : ℝ in Ioi (R^2),
      Forcing.zeroProfileDensity ell (1/R^3) A σ t u)-
        (-(1/R^3:ℝ):ℂ)*(closedInfinity ell-closedPrimitive ell
          ((-(1/R^3:ℝ):ℂ)*exteriorAnalyticRho (exteriorRayPoint A 0 σ (R^2))))‖)
      atTop (𝓝 0) := by
  have he := Forcing.actual_matched_zero_profile_forcing_tendsto ell hell hA hσ ht
  obtain ⟨U,_hU,hformula⟩ := actual_closed_forcing_tail_formula ell hell hA hσ
  apply he.congr'
  filter_upwards [Far.cubic_frequency_tendsto.eventually hformula,
    (tendsto_pow_atTop (by norm_num : 2≠0)).eventually (eventually_ge_atTop U)] with R hR hU
  rw [(hR (R^2) hU).2]

end RWZ.LowFrequencyBranchFirst.FreePath
