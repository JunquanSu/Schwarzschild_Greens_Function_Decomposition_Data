import RWZ.PhysicalBankMeromorphicAnalytic

namespace RWZ.PhysicalBankMeromorphic
open Set Filter Complex ExteriorJost
open scoped Topology

private theorem actual_numerator_analytic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X Y : ℝ) {s : ℂ}
    (hs : s ∈ rayDampingDomain σ) :
    AnalyticAt ℂ (fun t => (ContinuedUP.incoming p ell hell t).value (min X Y)*
      ContinuedUP.value p ell σ t (max X Y)) s :=
  (PhysicalIncidence.H_rows_strict_analytic p ell hell (min X Y) σ hs).1.mul
    (ContinuedUP.value_strict_analytic p ell hell hσ (max X Y) s hs)

/-- Actual full Green quotient is meromorphic on the entire strict bank.
No nonzero-denominator premise is needed for this statement. -/
theorem actual_green_meromorphic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X Y : ℝ) :
    MeromorphicOn (fun s => ContinuedUP.green p ell hell σ s X Y) (rayDampingDomain σ) := by
  intro s hs
  have he : (fun t => ContinuedUP.green p ell hell σ t X Y) =
      fun t => (ContinuedUP.incoming p ell hell t).value (min X Y)*
        ContinuedUP.value p ell σ t (max X Y)/ContinuedUP.fullW p ell hell σ t := rfl
  rw [he]
  exact (actual_numerator_analytic p ell hell hσ X Y hs).meromorphicAt.div'
    (PhysicalIncidence.fullW_strict_analytic p ell hell hσ s hs).meromorphicAt

theorem actual_green_analytic_off_zeros (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (X Y : ℝ) {s : ℂ}
    (hs : s ∈ rayDampingDomain σ) (hW : ContinuedUP.fullW p ell hell σ s≠0) :
    AnalyticAt ℂ (fun t => ContinuedUP.green p ell hell σ t X Y) s :=
  (actual_numerator_analytic p ell hell hσ X Y hs).div
    (PhysicalIncidence.fullW_strict_analytic p ell hell hσ s hs) hW

/-- The actual finite-frequency contour integrand, including its time
factor, is meromorphic in the bank. No arc/infinite interchange is inferred. -/
theorem actual_weighted_green_meromorphic (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) :
    MeromorphicOn (fun s => Complex.exp (s*(T:ℂ))*ContinuedUP.green p ell hell σ s X Y)
      (rayDampingDomain σ) := by
  intro s hs
  exact (by fun_prop : AnalyticAt ℂ (fun t : ℂ => Complex.exp (t*(T:ℂ))) s).meromorphicAt.mul'
    (actual_green_meromorphic p ell hell hσ X Y s hs)

end RWZ.PhysicalBankMeromorphic
