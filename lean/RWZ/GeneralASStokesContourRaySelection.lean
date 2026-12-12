import RWZ.GeneralASStokesContourActualAS
import RWZ.GeneralASStokesContourFarIntegral

namespace RWZ
open Set Filter Metric ExteriorCollar
open scoped Topology
set_option maxHeartbeats 1800000

theorem gasc_AS_time_rows (ell:ℕ) (hell:2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (t : ℝ) (ht:0≤t) :
    HasDerivAt (fun u => gascAS ell (strengthContourPoint σ u))
      (speed bankDerivativeTilt σ*gascASPrime ell (strengthContourPoint σ t)) t ∧
    HasDerivAt (fun u => speed bankDerivativeTilt σ*gascASPrime ell (strengthContourPoint σ u))
      ((speed bankDerivativeTilt σ)^2*((waeAS ell)^2+exteriorPotential .axial ell (strengthContourPoint σ t))*
        gascAS ell (strengthContourPoint σ t)) t := by
  have ha := strength_contour_time_derivative σ t
  have h0 := ((gasc_AS_derivative ell (strength_contour_point_domain hσ t)).comp (t:ℂ) ha).comp_ofReal
  have h1 := (((gasc_AS_prime_equation ell hell hσ (gasc_point_tube hσ ht)).comp (t:ℂ) ha).comp_ofReal).const_mul (speed bankDerivativeTilt σ)
  constructor
  · convert h0 using 1
    ring
  · convert h1 using 1
    ring

theorem gasc_AS_far_initial (ell:ℕ) (hell:2≤ell) {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    gascAS ell (strengthContourPoint σ 0)=gascFar ell σ 0 (waeAS ell) ∧
    gascASPrime ell (strengthContourPoint σ 0)=gascFarPrime ell σ 0 (waeAS ell) := by
  have hx : strengthContourPoint σ 0=base 1 bankDerivativeHeight σ := by simp [strengthContourPoint,point,base]
  have hr : 0<(base 1 bankDerivativeHeight σ).re := by simp [base]
  have hC := as_outgoing_actual_vertical_state ell hell (by norm_num : (0:ℝ)<1) hσ bankDerivativeHeight
  rw [←base_eq_vertical_point] at hC
  have hFar := far_closed_bank_overlap .axial ell hell (by norm_num : (0:ℝ)<1)
    (by norm_num : (1:ℝ)≤1) bank_derivative_height (bank_derivative_admissible hσ).2.2.1 hσ
    (gasc_disk_subset ell hell hσ (by simp)) (wae_as_nonzero ell hell)
    (by rw [wae_as_damping ell hell hσ])
  rw [hx,(gasc_AS_right ell hr).1,(gasc_AS_right ell hr).2]
  constructor
  · exact (congrArg Prod.fst hC).trans hFar.1.symm
  · exact (congrArg Prod.snd hC).trans hFar.2.symm

/-- Actual tilted Jost AS solution equals the same explicit physical
elementary solution along the entire far ray. Initial rows are obtained
from actual closed-bank overlap, then finite IVP uniqueness is proved. -/
theorem gasc_actual_AS_far (ell:ℕ) (hell:2≤ell) {σ t : ℝ} (hσ : σ=1 ∨ σ=-1) (ht : 0≤t) :
    gascFar ell σ t (waeAS ell)=gascAS ell (strengthContourPoint σ t) ∧
    gascFarPrime ell σ t (waeAS ell)=gascASPrime ell (strengthContourPoint σ t) := by
  let v := speed bankDerivativeTilt σ
  let a := fun u => v^2*((waeAS ell)^2+exteriorPotential .axial ell (strengthContourPoint σ u))
  have hq : Continuous (fun u => exteriorPotential .axial ell (strengthContourPoint σ u)) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact (exterior_potential_analytic .axial ell hell _ (strength_contour_point_domain hσ u)).continuousAt.comp
      (show ContinuousAt (fun t:ℝ => base 1 bankDerivativeHeight σ+speed bankDerivativeTilt σ*(t:ℂ)) u by fun_prop)
  have ha : Continuous a := by dsimp [a]; fun_prop
  have h0 (u : ℝ) (hu : 0≤u) := far_derivative .axial ell hell (bank_derivative_admissible hσ)
    (wae_as_nonzero ell hell) (by rw [gasc_as_damping ell]; exact div_nonneg (gasc_gamma_positive ell hell).le (by norm_num)) u
  have h1 (u : ℝ) (hu : 0≤u) : HasDerivAt (fun y => v*gascFarPrime ell σ y (waeAS ell))
      (a u*gascFar ell σ u (waeAS ell)) u := by
    convert (far_prime_derivative .axial ell hell (bank_derivative_admissible hσ)
      (wae_as_nonzero ell hell) (by rw [gasc_as_damping ell]; exact div_nonneg (gasc_gamma_positive ell hell).le (by norm_num)) hu).const_mul v using 1
    dsimp [a,v,gascFar,gascFarPrime,strengthContourPoint]
    ring
  have he := strength_contour_forward_unique ha h0 h1
    (fun u hu => (gasc_AS_time_rows ell hell hσ u hu).1)
    (fun u hu => (gasc_AS_time_rows ell hell hσ u hu).2)
    (gasc_AS_far_initial ell hell hσ).1.symm
    (congrArg (fun z:ℂ => v*z) (gasc_AS_far_initial ell hell hσ).2.symm) ht
  refine ⟨congrArg Prod.fst he,?_⟩
  exact mul_left_cancel₀ (speed_ne_zero bankDerivativeTilt hσ) (congrArg Prod.snd he)


end RWZ
