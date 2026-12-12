import RWZ.GeneralASStokesContourPrimitive
import RWZ.GeneralASStokesContourDownCalculus

namespace RWZ
open Set Filter Metric ExteriorCollar
open scoped Topology
set_option maxHeartbeats 1800000

theorem gasc_down_AS_value (ell:ℕ) (hell:2≤ell) {σ t:ℝ}
    (hσ:σ=1 ∨ σ=-1) (ht:0≤t) :
    (gascDown ell σ t (waeAS ell)).1=gascAS ell (descentPoint 1 bankDerivativeHeight σ t) := by
  have hd := descent_physical_closed_bank .axial ell hell (by norm_num : (0:ℝ)<1)
    (by norm_num : (1:ℝ)≤1) bank_derivative_height (bank_derivative_admissible hσ).2.2.1 hσ
    (gasc_disk_subset ell hell hσ (by simp)) (wae_as_nonzero ell hell)
    (by rw [wae_as_damping ell hell hσ]) ht
  have hx : 0<(descentPoint 1 bankDerivativeHeight σ t).re := by rw [descent_point_re]; norm_num
  have hs := congrArg Prod.fst (as_outgoing_actual_spatial_state ell hell hσ hx)
  change (descentState .axial ell 1 bankDerivativeHeight bankDerivativeTilt σ (waeAS ell) t).1= _
  rw [hd]
  change ExteriorJost.spatialJost .axial ell σ (waeAS ell) (descentPoint 1 bankDerivativeHeight σ t)= _
  exact hs.trans (gasc_AS_right ell hx).1.symm

theorem gasc_physical_far_derivative (ell:ℕ) (hell:2≤ell) {σ t:ℝ}
    (hσ:σ=1 ∨ σ=-1) (ht:0≤t) :
    HasDerivAt (fun u => gascPhysicalPrimitive ell (strengthContourPoint σ u))
      (speed bankDerivativeTilt σ*(gascFar ell σ t (waeAS ell))^2) t := by
  have hh := ((gasc_physical_primitive_derivative ell hell (strength_contour_point_domain hσ t)).comp
    (t:ℂ) (strength_contour_time_derivative σ t)).comp_ofReal
  convert hh using 1
  rw [(gasc_actual_AS_far ell hell hσ ht).1]
  ring

theorem gasc_physical_down_derivative (ell:ℕ) (hell:2≤ell) {σ t:ℝ}
    (hσ:σ=1 ∨ σ=-1) (ht:0≤t) :
    HasDerivAt (fun u => gascPhysicalPrimitive ell (descentPoint 1 bankDerivativeHeight σ u))
      (-ExteriorJost.speed σ*(gascDown ell σ t (waeAS ell)).1^2) t := by
  have hX : descentPoint 1 bankDerivativeHeight σ t∈exteriorAnalyticDomain := by
    left
    change 0<(descentPoint 1 bankDerivativeHeight σ t).re
    rw [descent_point_re]
    norm_num
  have hh := (gasc_physical_primitive_derivative ell hell hX).scomp t
    (descent_point_derivative 1 bankDerivativeHeight σ t)
  convert hh using 1
  rw [gasc_down_AS_value ell hell hσ ht]
  simp only [smul_eq_mul]

end RWZ
