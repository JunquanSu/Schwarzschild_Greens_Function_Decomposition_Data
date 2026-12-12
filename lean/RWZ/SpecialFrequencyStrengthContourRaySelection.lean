import RWZ.SpecialFrequencyStrengthContourActualAS
import RWZ.SpecialFrequencyStrengthContourFarIntegral

namespace RWZ
open Set Filter Metric ExteriorCollar
open scoped Topology
set_option maxHeartbeats 2200000

theorem strength_contour_point_domain {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (t : ℝ) :
    strengthContourPoint σ t ∈ exteriorAnalyticDomain := by
  by_cases ht : 0≤t
  · exact Or.inr (strength_contour_point_far hσ ht)
  · left
    change 0 < (point 1 bankDerivativeHeight bankDerivativeTilt σ t).re
    rw [point_re]
    dsimp [bankDerivativeTilt]
    linarith

theorem strength_contour_time_derivative (σ t : ℝ) :
    HasDerivAt (fun z:ℂ => base 1 bankDerivativeHeight σ+speed bankDerivativeTilt σ*z)
      (speed bankDerivativeTilt σ) (t:ℂ) := by
  simpa only [mul_one] using ((hasDerivAt_id (t:ℂ)).const_mul (speed bankDerivativeTilt σ)).const_add (base 1 bankDerivativeHeight σ)

theorem strength_contour_AS_time_rows {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (t : ℝ) :
    HasDerivAt (fun u => strengthContourAS (strengthContourPoint σ u))
      (speed bankDerivativeTilt σ*strengthContourASPrime (strengthContourPoint σ t)) t ∧
    HasDerivAt (fun u => speed bankDerivativeTilt σ*strengthContourASPrime (strengthContourPoint σ u))
      ((speed bankDerivativeTilt σ)^2*(16+exteriorPotential .axial 2 (strengthContourPoint σ t))*
        strengthContourAS (strengthContourPoint σ t)) t := by
  have ha := strength_contour_time_derivative σ t
  have h0 := ((strength_contour_AS_derivative (strength_contour_point_domain hσ t)).comp (t:ℂ) ha).comp_ofReal
  have h1 := (((strength_contour_AS_prime_derivative (strength_contour_point_domain hσ t)).comp (t:ℂ) ha).comp_ofReal).const_mul (speed bankDerivativeTilt σ)
  constructor
  · convert h0 using 1
    ring
  · convert h1 using 1
    ring

/-- Initial-state uniqueness on a finite forward interval. This lemma
uses the actual continuous scalar coefficient and both finite rows. -/
theorem strength_contour_forward_unique {a f fp g gp : ℝ → ℂ} (ha : Continuous a)
    (hf : ∀ t, 0≤t → HasDerivAt f (fp t) t)
    (hfp : ∀ t, 0≤t → HasDerivAt fp (a t*f t) t)
    (hg : ∀ t, 0≤t → HasDerivAt g (gp t) t)
    (hgp : ∀ t, 0≤t → HasDerivAt gp (a t*g t) t)
    (h0 : f 0=g 0) (h1 : fp 0=gp 0) {T : ℝ} (hT : 0≤T) :
    (f T,fp T)=(g T,gp T) := by
  let F := fun t => (f t,fp t)
  let G := fun t => (g t,gp t)
  let v := fun t (u:RadialState) => (u.2,a t*u.1)
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image (ha.norm.continuousOn (s:=Icc 0 T))
  have hv : ∀ t ∈ Ico 0 T, LipschitzOnWith ⟨1+max B 0,by positivity⟩ (v t) univ := by
    intro t ht
    exact (complex_horizon_linear_lipschitz (le_max_right B 0)
      ((hB (mem_image_of_mem _ ⟨ht.1,ht.2.le⟩)).trans (le_max_left B 0))).lipschitzOnWith
  have hF (t : ℝ) (ht : 0≤t) : HasDerivAt F (v t (F t)) t := (hf t ht).prodMk (hfp t ht)
  have hG (t : ℝ) (ht : 0≤t) : HasDerivAt G (v t (G t)) t := (hg t ht).prodMk (hgp t ht)
  exact ODE_solution_unique_of_mem_Icc_right hv
    (fun t ht => (hF t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hF t ht.1).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (fun t ht => (hG t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (hG t ht.1).hasDerivWithinAt) (fun _ _ => mem_univ _)
    (Prod.ext h0 h1) ⟨hT,le_rfl⟩

theorem strength_contour_AS_far_initial {σ : ℝ} (hσ : σ=1 ∨ σ=-1) :
    strengthContourAS (strengthContourPoint σ 0)=strengthContourFar σ 0 (-4) ∧
    strengthContourASPrime (strengthContourPoint σ 0)=strengthContourFarPrime σ 0 (-4) := by
  have hx : strengthContourPoint σ 0=base 1 bankDerivativeHeight σ := by simp [strengthContourPoint,point,base]
  have hr : 0<(base 1 bankDerivativeHeight σ).re := by simp [base]
  have hC := co_actual_vertical_state (by norm_num : (0:ℝ)<1) hσ bankDerivativeHeight
  rw [←base_eq_vertical_point] at hC
  have hFar := far_closed_bank_overlap .axial 2 (by norm_num) (by norm_num : (0:ℝ)<1)
    (by norm_num : (1:ℝ)≤1) bank_derivative_height (bank_derivative_admissible hσ).2.2.1 hσ
    (bank_derivative_disk_subset hσ (by simp)) (by norm_num : (-4:ℂ)≠0)
    (by simp [ExteriorJost.damping,ExteriorJost.speed,Complex.mul_re] : 0≤(ExteriorJost.damping (-4:ℂ) σ).re)
  rw [hx,(strength_contour_AS_right hr).1,(strength_contour_AS_right hr).2]
  constructor
  · exact (congrArg Prod.fst hC).trans hFar.1.symm
  · exact (congrArg Prod.snd hC).trans hFar.2.symm

/-- Actual tilted Jost AS solution equals the same explicit physical
elementary solution along the entire far ray. Initial rows are obtained
from actual closed-bank overlap, then finite IVP uniqueness is proved. -/
theorem strength_contour_actual_AS_far {σ t : ℝ} (hσ : σ=1 ∨ σ=-1) (ht : 0≤t) :
    strengthContourFar σ t (-4)=strengthContourAS (strengthContourPoint σ t) ∧
    strengthContourFarPrime σ t (-4)=strengthContourASPrime (strengthContourPoint σ t) := by
  let v := speed bankDerivativeTilt σ
  let a := fun u => v^2*(16+exteriorPotential .axial 2 (strengthContourPoint σ u))
  have hq : Continuous (fun u => exteriorPotential .axial 2 (strengthContourPoint σ u)) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact (exterior_potential_analytic .axial 2 (by norm_num) _ (strength_contour_point_domain hσ u)).continuousAt.comp
      (show ContinuousAt (fun t:ℝ => base 1 bankDerivativeHeight σ+speed bankDerivativeTilt σ*(t:ℂ)) u by fun_prop)
  have ha : Continuous a := by dsimp [a]; fun_prop
  have h0 (u : ℝ) (hu : 0≤u) := far_derivative .axial 2 (by norm_num) (bank_derivative_admissible hσ)
    (by norm_num : (-4:ℂ)≠0) (by rw [bank_derivative_AS_damping]; norm_num) u
  have h1 (u : ℝ) (hu : 0≤u) : HasDerivAt (fun y => v*strengthContourFarPrime σ y (-4))
      (a u*strengthContourFar σ u (-4)) u := by
    convert (far_prime_derivative .axial 2 (by norm_num) (bank_derivative_admissible hσ)
      (by norm_num : (-4:ℂ)≠0) (by rw [bank_derivative_AS_damping]; norm_num) hu).const_mul v using 1
    dsimp [a,v,strengthContourFar,strengthContourFarPrime,strengthContourPoint]
    ring
  have he := strength_contour_forward_unique ha h0 h1
    (fun u _ => (strength_contour_AS_time_rows hσ u).1)
    (fun u _ => (strength_contour_AS_time_rows hσ u).2)
    (strength_contour_AS_far_initial hσ).1.symm
    (congrArg (fun z:ℂ => v*z) (strength_contour_AS_far_initial hσ).2.symm) ht
  refine ⟨congrArg Prod.fst he,?_⟩
  exact mul_left_cancel₀ (speed_ne_zero bankDerivativeTilt hσ) (congrArg Prod.snd he)

end RWZ
