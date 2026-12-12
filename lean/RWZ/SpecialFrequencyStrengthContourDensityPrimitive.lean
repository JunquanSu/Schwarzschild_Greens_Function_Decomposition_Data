import RWZ.SpecialFrequencyStrengthContourPrimitive
import RWZ.SpecialFrequencyStrengthContourRational
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Convex

namespace RWZ
open Set Filter Metric
open scoped Topology
set_option maxHeartbeats 1800000

def strengthContourSlit : Set ℂ := {r | r-1∈Complex.slitPlane}
noncomputable def strengthContourAnchor : ℂ := (exteriorRho 1:ℂ)
noncomputable def strengthContourRadialPrimitive (r:ℂ) : ℂ :=
  strengthContourPrimitive strengthDerivativeDensity strengthContourAnchor r

theorem strength_contour_slit_open : IsOpen strengthContourSlit :=
  Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const)

theorem strength_contour_slit_star : StarConvex ℝ strengthContourAnchor strengthContourSlit := by
  have hp : 0<exteriorRho 1-1 := by linarith [exterior_rho_gt_one 1]
  have hs := Complex.starConvex_ofReal_slitPlane hp
  have he : ((exteriorRho 1-1:ℝ):ℂ)=strengthContourAnchor-1 := by simp [strengthContourAnchor]
  rw [he] at hs
  intro y hy u v hu hv huv
  have hh := hs hy hu hv huv
  change u • strengthContourAnchor+v • y-1∈Complex.slitPlane
  convert hh using 1
  simp only [Complex.real_smul]
  have hsum : (u:ℂ)+(v:ℂ)=1 := by exact_mod_cast huv
  linear_combination hsum

theorem strength_contour_density_analytic {r:ℂ} (h0:r≠0) (h1:r-1≠0) :
    AnalyticAt ℂ strengthDerivativeDensity r := by
  have hp : Differentiable ℂ (fun z => coNumerator.eval z) := fun z => (coNumerator.hasDerivAt z).differentiableAt
  have he : AnalyticAt ℂ (fun z:ℂ => Complex.exp (8*z)) r :=
    analyticAt_cexp.comp (analyticAt_const.mul analyticAt_id)
  exact (he.mul ((hp.analyticAt r).pow 2)).div
    (analyticAt_id.mul ((analyticAt_id.sub analyticAt_const).pow 9)) (mul_ne_zero h0 (pow_ne_zero 9 h1))

/-- Explicitly constructed primitive of the ACTUAL density on its
physical radial slit. Exactness is proved from source analyticity. -/
theorem strength_contour_radial_primitive_derivative {r:ℂ} (hr:r∈strengthContourSlit) :
    HasDerivAt strengthContourRadialPrimitive (strengthDerivativeDensity r) r := by
  have hA : AnalyticOnNhd ℂ strengthDerivativeDensity strengthContourSlit := by
    intro z hz
    exact strength_contour_density_analytic (exterior_slit_rho_ne_zero hz) (Complex.slitPlane_ne_zero hz)
  exact strength_contour_construct_primitive strength_contour_slit_open strength_contour_slit_star
    (fun z hz => (hA z hz).differentiableAt.hasDerivAt) hA.deriv.continuousOn hr

end RWZ
