import RWZ.SphericalVolterraPrimitiveResidues
import RWZ.SphericalVolterraPrimitiveIntegral

/-! FREE scaled spherical reference only. Actual Schwarz matching, physical
branch coefficients and contour errors belong to the separate consumer. -/
namespace RWZ.SphericalVolterraPrimitive
open Complex

/-- Minimal consumer facade: actual closed filled kernel, its unit jets,
and exact residues of the two kernel quotients and closed forcing. -/
theorem local_germ_ready (ell : ℕ) (hell : 1≤ell) :
    AnalyticAt ℂ (kernel ell) 0 ∧ AnalyticAt ℂ (kernelUnit ell) 0 ∧
    kernelUnit ell 0=1/((2*ell+1:ℕ):ℂ) ∧ deriv (kernelUnit ell) 0=0 ∧
    HasLaurentPrincipalPart (fun w => kernel ell w/w^2) 0 (1/((2*ell+1:ℕ):ℂ)) ∧
    HasLaurentPrincipalPart (fun w => kernel ell w/w^3) (1/((2*ell+1:ℕ):ℂ)) 0 ∧
    HasLaurentPrincipalPart (forcing ell)
      ((3-(ell:ℂ)*((ell:ℂ)+2))/((2*ell+1:ℕ):ℂ)) 1 :=
  ⟨kernel_analytic ell hell,kernel_unit_analytic ell hell,(kernel_unit_jet ell hell).1,
    (kernel_unit_jet ell hell).2,kernel_square_residue ell hell,
    kernel_cube_residue ell hell,forcing_residue ell hell⟩

end RWZ.SphericalVolterraPrimitive
