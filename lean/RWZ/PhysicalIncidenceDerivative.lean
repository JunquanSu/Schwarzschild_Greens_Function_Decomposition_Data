import RWZ.PhysicalIncidenceFrequency
import Mathlib.Analysis.Complex.Liouville

namespace RWZ.PhysicalIncidence
open Set Filter MeasureTheory GreenKernel ExteriorJost Metric
open scoped Topology

/-- Exact parameter derivative of the ACTUAL normalized Wronskian.
The full-W derivative exists by the actual strict-bank analytic theorem. -/
theorem Ainc_hasDerivAt (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ=1 ∨ σ=-1) (hs : s ∈ rayDampingDomain σ) :
    HasDerivAt (Ainc p ell hell σ)
      (deriv (ContinuedUP.fullW p ell hell σ) s/(-2*s)+
        ContinuedUP.fullW p ell hell σ s/(2*s^2)) s := by
  have hs0 := ((ContinuedUP.strict_subset_closed σ) hs).2
  have hF := (fullW_strict_analytic p ell hell hσ s hs).differentiableAt.hasDerivAt
  have hden : HasDerivAt (fun t : ℂ => -2*t) (-2) s := by
    simpa using (hasDerivAt_id s).const_mul (-2:ℂ)
  have hd := hF.div hden (mul_ne_zero (by norm_num) hs0)
  convert hd using 1
  field_simp [hs0]
  ring

theorem Ainc_derivative (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ=1 ∨ σ=-1) (hs : s ∈ rayDampingDomain σ) :
    deriv (Ainc p ell hell σ) s = deriv (ContinuedUP.fullW p ell hell σ) s/(-2*s)+
      ContinuedUP.fullW p ell hell σ s/(2*s^2) :=
  (Ainc_hasDerivAt p ell hell hσ hs).deriv

/-- Only a LOCAL nonzero incidence value is required for the reciprocal
analytic germ. This is not an inverse-incidence magnitude estimate. -/
theorem reciprocal_analytic_at (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ=1 ∨ σ=-1) (hs : s ∈ rayDampingDomain σ)
    (hA : Ainc p ell hell σ s ≠ 0) :
    AnalyticAt ℂ (fun t => 1/Ainc p ell hell σ t) s :=
  analyticAt_const.div (Ainc_strict_analytic p ell hell hσ s hs) hA

theorem reciprocal_UHP_analytic_at (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ=1 ∨ σ=-1) (hs : s ∈ rayDampingDomain σ)
    (hre : 0 < s.re) : AnalyticAt ℂ (fun t => 1/Ainc p ell hell σ t) s :=
  reciprocal_analytic_at p ell hell hσ hs (Ainc_closed_nonzero p ell hell hσ hre.le
    ((ContinuedUP.strict_subset_closed σ) hs).2 hs.le)

/-- CONDITIONAL Cauchy instrument for the SAME actual coefficient.
The circle magnitude bound is an EXPLICIT UNPROVED physical input here;
this consumer does not establish N1 or an inverse-incidence bound. -/
theorem Ainc_cauchy_given_circle_bound (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {c : ℂ} {R C : ℝ} (hR : 0 < R)
    (hsub : closedBall c R ⊆ rayDampingDomain σ)
    (hbound : ∀ z ∈ sphere c R, ‖Ainc p ell hell σ z‖ ≤ C) :
    ‖deriv (Ainc p ell hell σ) c‖ ≤ C/R := by
  have hd : DifferentiableOn ℂ (Ainc p ell hell σ) (closure (ball c R)) := by
    rw [closure_ball c hR.ne']
    exact (Ainc_strict_analytic p ell hell hσ).differentiableOn.mono hsub
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hd.diffContOnCl hbound

end RWZ.PhysicalIncidence

#print axioms RWZ.PhysicalIncidence.Ainc_hasDerivAt
#print axioms RWZ.PhysicalIncidence.reciprocal_UHP_analytic_at
#print axioms RWZ.PhysicalIncidence.Ainc_cauchy_given_circle_bound
