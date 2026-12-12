import RWZ.StaticInfinity
import RWZ.LowFrequencyAmplitudeVerticalAsymptotic

/-! Actual finite static RW horizon polynomial, complex map/evaluation only.
No static-UP extension, matching or leading-bound premise. -/
namespace RWZ.StaticHorizonComplex
open Set Filter Polynomial ExteriorJost
open scoped Topology

noncomputable def polynomial (ell : ℕ) : ℂ[X] :=
  (staticRWHorizonPolynomial ell).map (algebraMap ℝ ℂ)

noncomputable def value (ell : ℕ) (Z : ℂ) : ℂ :=
  (polynomial ell).eval (exteriorAnalyticRho Z)

noncomputable def first (ell : ℕ) (Z : ℂ) : ℂ :=
  (polynomial ell).derivative.eval (exteriorAnalyticRho Z)*
    ((exteriorAnalyticRho Z-1)/exteriorAnalyticRho Z)

theorem rho_nonzero {Z : ℂ} (hZ : Z∈exteriorAnalyticDomain) : exteriorAnalyticRho Z≠0 :=
  exterior_slit_rho_ne_zero (exterior_analytic_inverse Z hZ).1

theorem rho_hasDeriv {Z : ℂ} (hZ : Z∈exteriorAnalyticDomain) :
    HasDerivAt exteriorAnalyticRho ((exteriorAnalyticRho Z-1)/exteriorAnalyticRho Z) Z := by
  convert low_frequency_amplitude_sheet_rho_derivative Z hZ using 1
  dsimp [lowFrequencyAmplitudeF]
  field_simp [rho_nonzero hZ]

theorem polynomial_cleared_ode (ell : ℕ) (hell : 2≤ell) (r : ℂ) :
    r^2*(r-1)*(polynomial ell).derivative.derivative.eval r+
      r*(polynomial ell).derivative.eval r-
      ((multipoleL ell:ℂ)*r-3)*(polynomial ell).eval r=0 := by
  let P := staticRWHorizonPolynomial ell
  have hL : multipoleL ell = (((ell-2:ℕ):ℝ)+2)*(((ell-2:ℕ):ℝ)+3) := by
    unfold multipoleL
    rw [Nat.cast_sub hell]
    push_cast
    ring
  have hz : (X^2*(X-1)*P.derivative.derivative+X*P.derivative-
      (C (multipoleL ell)*X-3)*P : ℝ[X])=0 := by
    apply Polynomial.funext
    intro x
    simpa only [eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_one,eval_C,eval_ofNat,
      eval_zero,hL,P,staticRWHorizonPolynomial] using static_rw_polynomial_cleared_ode (ell-2) x
  have hm := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hz
  have he := congrArg (Polynomial.eval r) hm
  simpa [P,polynomial,←derivative_map] using he

theorem value_hasDeriv (ell : ℕ) {Z : ℂ} (hZ : Z∈exteriorAnalyticDomain) :
    HasDerivAt (value ell) (first ell Z) Z :=
  ((polynomial ell).hasDerivAt (exteriorAnalyticRho Z)).comp Z (rho_hasDeriv hZ)

theorem radial_algebra (r L a b c : ℂ) (hr : r≠0)
    (hc : r^2*(r-1)*c+r*b-(L*r-3)*a=0) :
    c*((r-1)/r)^2+b*(((r-1)/r)/r^2)=((r-1)*(L*r-3)/r^4)*a := by
  apply sub_eq_zero.mp
  calc
    _ = ((r-1)/r^4)*(r^2*(r-1)*c+r*b-(L*r-3)*a) := by
      field_simp [hr]
      ring
    _ = 0 := by rw [hc,mul_zero]

theorem first_hasDeriv (ell : ℕ) (hell : 2≤ell) {Z : ℂ} (hZ : Z∈exteriorAnalyticDomain) :
    HasDerivAt (first ell) (exteriorPotential .axial ell Z*value ell Z) Z := by
  let r := exteriorAnalyticRho Z
  have hn : r≠0 := rho_nonzero hZ
  have hv : HasDerivAt (fun W : ℂ => (exteriorAnalyticRho W-1)/exteriorAnalyticRho W)
      (((r-1)/r)/r^2) Z := by
    convert ((rho_hasDeriv hZ).sub_const 1).div (rho_hasDeriv hZ) hn using 1
    dsimp [r]
    field_simp [hn]
    ring
  have hd := (((polynomial ell).derivative.hasDerivAt r).comp Z (rho_hasDeriv hZ)).mul hv
  apply hd.congr_deriv
  have hc := polynomial_cleared_ode ell hell r
  change _ = exteriorPotential .axial ell Z*value ell Z
  dsimp [exteriorPotential,exteriorRadialQ,complexRWPotential,value]
  change _ = ((r-1)*((multipoleL ell:ℂ)*r-3)/r^4)*(polynomial ell).eval r
  have he := radial_algebra r (multipoleL ell:ℂ) ((polynomial ell).eval r)
    ((polynomial ell).derivative.eval r) ((polynomial ell).derivative.derivative.eval r) hn hc
  convert he using 1
  ring

/-- Both ordinary spatial complex-Z rows, on the actual glued exterior sheet. -/
theorem ordinary_rows (ell : ℕ) (hell : 2≤ell) {Z : ℂ} (hZ : Z∈exteriorAnalyticDomain) :
    HasDerivAt (value ell) (first ell Z) Z ∧
    HasDerivAt (deriv (value ell)) (exteriorPotential .axial ell Z*value ell Z) Z := by
  refine ⟨value_hasDeriv ell hZ,?_⟩
  apply (first_hasDeriv ell hell hZ).congr_of_eventuallyEq
  filter_upwards [exterior_analytic_domain_open.mem_nhds hZ] with W hW
  exact (value_hasDeriv ell hW).deriv

theorem zero_RW_ODE (ell : ℕ) (hell : 2≤ell) {Z : ℂ} (hZ : Z∈exteriorAnalyticDomain) :
    deriv (deriv (value ell)) Z = exteriorPotential .axial ell Z*value ell Z :=
  (ordinary_rows ell hell hZ).2.deriv

end RWZ.StaticHorizonComplex
#print axioms RWZ.StaticHorizonComplex.ordinary_rows
