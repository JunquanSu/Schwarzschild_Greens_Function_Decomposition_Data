import RWZ.LowFrequencyBranchFirstMatchedGerm

namespace RWZ.LowFrequencyBranchFirst.Matched
open Set Filter MeasureTheory
open scoped Topology

/-- Division by the actual s=-R^-3 preserves the proved little-o error.
This instrument is immediately consumed by the SAME actual near/far
and zero-tail errors, not asserted as their physical estimate. -/
theorem matched_division_limit {f : ℝ→ℂ}
    (hf : Tendsto (fun R : ℝ => R^3*‖f R‖) atTop (𝓝 0)) :
    Tendsto (fun R : ℝ => f R/laplace R) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply hf.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  have hRp : 0<R := by linarith
  have hν : 0<frequency R := by dsimp [frequency];positivity
  rw [norm_div]
  have hs : ‖laplace R‖=frequency R := by
    simp only [laplace,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hν]
  rw [hs]
  dsimp [frequency]
  field_simp [hRp.ne']
  ring

noncomputable def nonzeroFar (ell : ℕ) (A σ t R : ℝ) : ℂ :=
  ∫ u : ℝ in Ioi (R^2),Forcing.zeroProfileDensity ell (frequency R) A σ t u

noncomputable def zeroFar (ell : ℕ) (A σ t R : ℝ) : ℂ :=
  ∫ u : ℝ in Ioi (R^2),lowFrequencyAmplitudeVerticalKernel ell 0 A σ t u*
    lowFrequencyAmplitudeVerticalR ell 0 A σ u*lowFrequencyAmplitudeVerticalZeroRatio ell A σ u

theorem actual_nonzero_far_endpoint_error (ell : ℕ) (hell : 2≤ell)
    {A σ t : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) (ht : 0≤t) :
    Tendsto (fun R : ℝ => (nonzeroFar ell A σ t R-
      laplace R*(FreePath.closedInfinity ell-FreePath.closedPrimitive ell (point A σ R)))/laplace R)
      atTop (𝓝 0) := by
  apply matched_division_limit
  exact FreePath.actual_zero_profile_far_primitive_tendsto ell hell hA hσ ht

theorem actual_zero_far_pole_error (ell : ℕ) (hell : 2≤ell)
    {A σ t : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) (ht : 0≤t) :
    Tendsto (fun R : ℝ => (zeroFar ell A σ t R-ZeroTail.poleCoefficient ell/radius A σ R)/laplace R)
      atTop (𝓝 0) := by
  apply matched_division_limit
  exact ZeroTail.actual_matched_zero_tail_tendsto ell hell hA hσ ht

end RWZ.LowFrequencyBranchFirst.Matched
