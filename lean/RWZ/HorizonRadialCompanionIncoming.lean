import RWZ.HorizonRadialCompanionAnchor
import RWZ.ContinuedUPKernel

namespace RWZ.HorizonRadialCompanion
open Complex

/-- Exact identification with the existing source-companion object used by
HorizonCutCancellation.reducedW, including its ORDINARY X-derivative.
Only physical range and an actual positive radial anchor are inputs. -/
theorem actual_source_companion_radial_rows (ell : ℕ) (hell : 2≤ell) {N : ℕ} (hN : 0<N)
    {q : ℝ} (hq : 0<q) (hr : q<radius) :
    (ContinuedUP.incoming .axial ell hell ((N:ℂ)/2)).value (realCoordinate q)=
      value (multipoleL ell) ((N:ℂ)/2) Complex.log (q:ℂ) ∧
    deriv (ContinuedUP.incoming .axial ell hell ((N:ℂ)/2)).value (realCoordinate q)=
      first (multipoleL ell) ((N:ℂ)/2) Complex.log (q:ℂ) := by
  change canonicalHorizon (horizonUpperModesExpansion .axial ell hell) ((N:ℂ)/2) (realCoordinate q)=_ ∧
    deriv (canonicalHorizon (horizonUpperModesExpansion .axial ell hell) ((N:ℂ)/2)) (realCoordinate q)=_
  exact actual_canonical_radial_rows ell hell hN hq hr

end RWZ.HorizonRadialCompanion
