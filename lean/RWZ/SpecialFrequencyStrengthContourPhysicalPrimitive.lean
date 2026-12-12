import RWZ.SpecialFrequencyStrengthContourDensityPrimitive
import RWZ.SpecialFrequencyStrengthContourRaySelection
import RWZ.SpecialFrequencyStrengthContourDownCalculus

namespace RWZ
open Set Filter Metric ExteriorCollar
open scoped Topology
set_option maxHeartbeats 2000000

noncomputable def strengthContourPhysicalPrimitive (X:ℂ) : ℂ :=
  strengthContourRadialPrimitive (exteriorAnalyticRho X)

theorem strength_contour_density_pullback {X:ℂ} (hX:X∈exteriorAnalyticDomain) :
    strengthDerivativeDensity (exteriorAnalyticRho X)*(exteriorAnalyticRho X-1)/exteriorAnalyticRho X =
      (strengthContourAS X)^2 := by
  let r := exteriorAnalyticRho X
  have hi := exterior_analytic_inverse X hX
  have h0 : r≠0 := exterior_slit_rho_ne_zero hi.1
  have h1 : r-1≠0 := Complex.slitPlane_ne_zero hi.1
  rw [strength_contour_AS_radial hX]
  change strengthDerivativeDensity r*(r-1)/r=(Complex.exp (4*r)*coNumerator.eval r/(r*(r-1)^4))^2
  have he : Complex.exp (4*r)^2=Complex.exp (8*r) := by
    rw [pow_two,←Complex.exp_add]
    congr 1
    ring
  rw [div_pow,mul_pow,he,strengthDerivativeDensity]
  field_simp [h0,h1]
  <;> ring

/-- Exact radial-to-physical source measure. The AS fourth power and
the Jacobian are both derived on the same nonperiodic physical sheet. -/
theorem strength_contour_physical_primitive_derivative {X:ℂ} (hX:X∈exteriorAnalyticDomain) :
    HasDerivAt strengthContourPhysicalPrimitive ((strengthContourAS X)^2) X := by
  have hi := exterior_analytic_inverse X hX
  have hh := (strength_contour_radial_primitive_derivative hi.1).comp X
    (strength_contour_inverse_derivative hX)
  convert hh using 1
  rw [←strength_contour_density_pullback hX]
  ring

theorem strength_contour_down_AS_value {σ t:ℝ} (hσ:σ=1 ∨ σ=-1) (ht:0≤t) :
    (strengthContourDown σ t (-4)).1=strengthContourAS (descentPoint 1 bankDerivativeHeight σ t) := by
  have hd := descent_physical_closed_bank .axial 2 (by norm_num) (by norm_num : (0:ℝ)<1)
    (by norm_num : (1:ℝ)≤1) bank_derivative_height (bank_derivative_admissible hσ).2.2.1 hσ
    (bank_derivative_disk_subset hσ (by simp)) (by norm_num : (-4:ℂ)≠0)
    (by simp [ExteriorJost.damping,ExteriorJost.speed,Complex.mul_re] : 0≤(ExteriorJost.damping (-4:ℂ) σ).re) ht
  have hx : descentPoint 1 bankDerivativeHeight σ t=exteriorRayPoint 1 0 σ (bankDerivativeHeight-t) := by
    rw [ExteriorJost.ray_affine_identity]
    dsimp [descentPoint,base,ExteriorJost.speed]
    push_cast
    ring
  have hc := congrArg Prod.fst (co_actual_vertical_state (by norm_num : (0:ℝ)<1) hσ (bankDerivativeHeight-t))
  have hs := ExteriorJost.spatial_jost_ray .axial 2 1 σ (bankDerivativeHeight-t) (-4)
  rw [←hx] at hc hs
  have he : coU (descentPoint 1 bankDerivativeHeight σ t)=
      ExteriorJost.spatialJost .axial 2 σ (-4) (descentPoint 1 bankDerivativeHeight σ t) := hc.trans hs.symm
  change (descentState .axial 2 1 bankDerivativeHeight bankDerivativeTilt σ (-4) t).1=_
  rw [hd]
  change ExteriorJost.spatialJost .axial 2 σ (-4) (descentPoint 1 bankDerivativeHeight σ t)=_
  rw [←he]
  exact (strength_contour_AS_right (by rw [descent_point_re]; norm_num)).1.symm

theorem strength_contour_physical_far_derivative {σ t:ℝ} (hσ:σ=1 ∨ σ=-1) (ht:0≤t) :
    HasDerivAt (fun u => strengthContourPhysicalPrimitive (strengthContourPoint σ u))
      (speed bankDerivativeTilt σ*(strengthContourFar σ t (-4))^2) t := by
  have hh := ((strength_contour_physical_primitive_derivative (strength_contour_point_domain hσ t)).comp
    (t:ℂ) (strength_contour_time_derivative σ t)).comp_ofReal
  convert hh using 1
  rw [(strength_contour_actual_AS_far hσ ht).1]
  ring

theorem strength_contour_physical_down_derivative {σ t:ℝ} (hσ:σ=1 ∨ σ=-1) (ht:0≤t) :
    HasDerivAt (fun u => strengthContourPhysicalPrimitive (descentPoint 1 bankDerivativeHeight σ u))
      (-ExteriorJost.speed σ*(strengthContourDown σ t (-4)).1^2) t := by
  have hX : descentPoint 1 bankDerivativeHeight σ t∈exteriorAnalyticDomain := by
    left
    change 0<(descentPoint 1 bankDerivativeHeight σ t).re
    rw [descent_point_re]
    norm_num
  have hh := (strength_contour_physical_primitive_derivative hX).scomp t
    (descent_point_derivative 1 bankDerivativeHeight σ t)
  convert hh using 1
  rw [strength_contour_down_AS_value hσ ht]
  simp only [smul_eq_mul]

end RWZ
