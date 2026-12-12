import RWZ.StaticHorizonComplexPolynomial

namespace RWZ.StaticHorizonComplex
open Set Filter Polynomial
open scoped Topology

theorem real_value (ell : ℕ) {x : ℝ} (hx : 0<x) :
    value ell (x:ℂ) = (staticInfinityHorizon .axial ell x:ℂ) := by
  dsimp [value,polynomial]
  rw [exterior_analytic_rho_right (x:ℂ) hx,exterior_complex_real,eval_map]
  exact Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) (exteriorRho x)

theorem real_first (ell : ℕ) {x : ℝ} (hx : 0<x) :
    first ell (x:ℂ) = ((deriv (staticInfinityHorizon .axial ell) x:ℝ):ℂ) := by
  rw [static_infinity_rw_first_formula]
  dsimp [first,polynomial]
  rw [exterior_analytic_rho_right (x:ℂ) hx,exterior_complex_real,derivative_map,eval_map]
  have he := Polynomial.eval₂_at_apply (p := (staticRWHorizonPolynomial ell).derivative)
    (algebraMap ℝ ℂ) (exteriorRho x)
  change (staticRWHorizonPolynomial ell).derivative.eval₂ (algebraMap ℝ ℂ) (exteriorRho x:ℂ) = _ at he
  rw [he]
  push_cast
  rfl

theorem real_physical_value (ell : ℕ) (hell : 2≤ell) {x : ℝ} (hx : 0<x) :
    value ell (x:ℂ) = canonicalHorizon (physicalRWExpansion (multipoleL ell)) 0 x := by
  rw [real_value ell hx]
  exact (static_rw_canonical_ell ell hell x).symm

theorem real_physical_hasDeriv (ell : ℕ) (hell : 2≤ell) {x : ℝ} (hx : 0<x) :
    HasDerivAt (canonicalHorizon (physicalRWExpansion (multipoleL ell)) 0) (first ell (x:ℂ)) x := by
  have hd := (value_hasDeriv ell (Or.inl hx)).comp_ofReal
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx] with y hy
  exact (real_physical_value ell hell hy).symm

/-- Genuine physical real restriction of both ordinary spatial rows. -/
theorem real_physical_rows (ell : ℕ) (hell : 2≤ell) {x : ℝ} (hx : 0<x) :
    value ell (x:ℂ) = canonicalHorizon (physicalRWExpansion (multipoleL ell)) 0 x ∧
    deriv (value ell) (x:ℂ) = deriv (canonicalHorizon (physicalRWExpansion (multipoleL ell)) 0) x := by
  refine ⟨real_physical_value ell hell hx,?_⟩
  rw [(value_hasDeriv ell (Or.inl hx)).deriv,(real_physical_hasDeriv ell hell hx).deriv]

end RWZ.StaticHorizonComplex
#print axioms RWZ.StaticHorizonComplex.real_physical_rows
