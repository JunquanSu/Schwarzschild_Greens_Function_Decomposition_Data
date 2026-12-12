import RWZ.GeneralASStokesContourDensity

namespace RWZ
open Set Filter Metric
open scoped Topology

noncomputable def gascRadialPrimitive (ell:ℕ) (r:ℂ) : ℂ :=
  strengthContourPrimitive (gascDensity ell) strengthContourAnchor r

theorem gasc_radial_primitive_derivative (ell:ℕ) {r:ℂ} (hr:r∈strengthContourSlit) :
    HasDerivAt (gascRadialPrimitive ell) (gascDensity ell r) r := by
  have hA : AnalyticOnNhd ℂ (gascDensity ell) strengthContourSlit :=
    fun z hz => gasc_density_analytic ell (exterior_slit_rho_ne_zero hz) (Complex.slitPlane_ne_zero hz)
  exact strength_contour_construct_primitive strength_contour_slit_open strength_contour_slit_star
    (fun z hz => (hA z hz).differentiableAt.hasDerivAt) hA.deriv.continuousOn hr

noncomputable def gascPhysicalPrimitive (ell:ℕ) (X:ℂ) : ℂ :=
  gascRadialPrimitive ell (exteriorAnalyticRho X)

theorem gasc_physical_primitive_derivative (ell:ℕ) (hell:2≤ell) {X:ℂ}
    (hX:X∈exteriorAnalyticDomain) :
    HasDerivAt (gascPhysicalPrimitive ell) ((gascAS ell X)^2) X := by
  have hh := (gasc_radial_primitive_derivative ell (exterior_analytic_inverse X hX).1).comp X
    (strength_contour_inverse_derivative hX)
  rw [gasc_density_pullback ell hell hX] at hh
  exact hh

end RWZ
