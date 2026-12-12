import RWZ.HorizonCutCancellationDenominator

namespace RWZ.HorizonCutCancellation
open Complex Filter
open scoped Topology

/-- A quotient of correctly filled rows; it is an analytic extension
ONLY when the proved center denominator is nonzero. Its field-assigned
value at a zero denominator is not asserted to be a finite part. -/
noncomputable def clearedKernel (p : Parity) (ell : ℕ) (hell : 2≤ell) (σ : ℝ)
    (N : ℕ) (s : ℂ) (X Y : ℝ) : ℂ :=
  clearedValue p ell hell N s (min X Y)*(bankDerivativeUPState p ell σ s (max X Y)).1/
    clearedW p ell hell σ N s

theorem actual_kernel_punctured_eq (p : Parity) (ell : ℕ) (hell : 2≤ell) (σ : ℝ)
    (N : ℕ) {s : ℂ} (hs : s≠latticePoint N) (X Y : ℝ) :
    clearedKernel p ell hell σ N s X Y=FrequencyContourMeromorphic.germGreen p ell hell σ s X Y := by
  unfold clearedKernel FrequencyContourMeromorphic.germGreen
  rw [(actual_cleared_rows_off_point p ell hell N hs (min X Y)).1,
    actual_cleared_W_off_point p ell hell σ N hs]
  rw [mul_assoc,mul_div_mul_left _ _ (sub_ne_zero.mpr hs)]

/-- True analytic extension for EVERY source and observer when the
actual remaining incidence is nonzero. This conditional corollary does
not discharge the remaining non-AS physical nonzero-incidence problem. -/
theorem actual_nonAS_kernel_extension (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) (N : ℕ) (hN : 0<N) (hne : N≠removableASIndex ell)
    (hW : reducedW p ell hell σ N≠0) (X Y : ℝ) :
    AnalyticAt ℂ (fun s => clearedKernel p ell hell σ N s X Y) (latticePoint N) ∧
    (fun s => clearedKernel p ell hell σ N s X Y) =ᶠ[𝓝[≠] (latticePoint N)]
      (fun s => FrequencyContourMeromorphic.germGreen p ell hell σ s X Y) := by
  have hc := (actual_nonAS_cleared_W_nonzero_iff p ell hell hσ N hN hne).mpr hW
  have hh := (actual_cleared_rows_analytic p ell hell N hN (min X Y)).1
  have hu := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp
    (actual_UP_analytic p ell hell hσ N hN (max X Y))
  refine ⟨(hh.mul hu).div (actual_cleared_W_analytic p ell hell hσ N hN) hc,?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact actual_kernel_punctured_eq p ell hell σ N hs X Y

end RWZ.HorizonCutCancellation
