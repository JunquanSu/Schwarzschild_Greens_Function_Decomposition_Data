import RWZ.SpecialFrequencyStrengthContourFarBounds

namespace RWZ
open Set Filter Metric ExteriorCollar
open scoped Topology
set_option maxHeartbeats 1600000

/-- The actual glued inverse, with its physical unwrapped X coordinate.
No periodic reset of the exterior sheet is made. -/
noncomputable def strengthContourRho (σ t : ℝ) : ℂ :=
  exteriorAnalyticRho (strengthContourPoint σ t)

theorem strength_contour_point_far {σ t : ℝ} (hσ : σ=1 ∨ σ=-1) (ht : 0≤t) :
    strengthContourPoint σ t ∈ exteriorFarDomain :=
  point_far_domain (bank_derivative_admissible hσ) ht

theorem strength_contour_rho_inverse {σ t : ℝ} (hσ : σ=1 ∨ σ=-1) (ht : 0≤t) :
    strengthContourRho σ t-1 ∈ Complex.slitPlane ∧
      strengthContourRho σ t+Complex.log (strengthContourRho σ t-1) = strengthContourPoint σ t :=
  exterior_analytic_inverse _ (Or.inr (strength_contour_point_far hσ ht))

theorem strength_contour_rho_far {σ t : ℝ} (hσ : σ=1 ∨ σ=-1) (ht : 0≤t) :
    strengthContourRho σ t=exteriorFarRho (strengthContourPoint σ t) :=
  exterior_analytic_rho_far _ (strength_contour_point_far hσ ht)

theorem strength_contour_rho_norms {σ t : ℝ} (hσ : σ=1 ∨ σ=-1) (ht : 0≤t) :
    3*(bankDerivativeHeight+t)/4 ≤ ‖strengthContourRho σ t‖ ∧
      1 ≤ ‖strengthContourRho σ t-1‖ := by
  have hF := exterior_far_inverse _ (strength_contour_point_far hσ ht)
  have hX := point_norm_lower (bank_derivative_admissible hσ) ht
  change bankDerivativeHeight+t ≤ ‖strengthContourPoint σ t‖ at hX
  have hB : 8<bankDerivativeHeight := by
    have hh := ExteriorCollar.far_height_large
    dsimp [bankDerivativeHeight]; linarith
  rw [←strength_contour_rho_far hσ ht] at hF
  have hn := norm_sub_norm_le (strengthContourRho σ t) (1:ℂ)
  norm_num only [norm_one] at hn
  constructor <;> linarith [hF.2.2.2]

/-- Sign and linear escape in the ACTUAL radial images of the two rays.
The bounded argument is retained explicitly, rather than identifying X
modulo 2 pi i. These bounds do not by themselves assert a contour winding. -/
theorem strength_contour_rho_coordinates {σ t : ℝ} (hσ : σ=1 ∨ σ=-1) (ht : 0≤t) :
    bankDerivativeHeight+t-Real.pi ≤ σ*(strengthContourRho σ t).im ∧
      (strengthContourRho σ t).re ≤ 1-t/8 := by
  have hi := (strength_contour_rho_inverse hσ ht).2
  have him := congrArg Complex.im hi
  have hre := congrArg Complex.re hi
  have ha := Complex.abs_arg_le_pi (strengthContourRho σ t-1)
  have hl := Real.log_nonneg (strength_contour_rho_norms hσ ht).2
  change (exteriorComplexTortoise (strengthContourRho σ t)).im = _ at him
  rw [exterior_tortoise_im] at him
  change (exteriorComplexTortoise (strengthContourRho σ t)).re = _ at hre
  rw [exterior_tortoise_re] at hre
  change _ = (point 1 bankDerivativeHeight bankDerivativeTilt σ t).im at him
  change _ = (point 1 bankDerivativeHeight bankDerivativeTilt σ t).re at hre
  rw [point_im] at him
  rw [point_re] at hre
  dsimp [bankDerivativeTilt] at hre
  constructor
  · rcases hσ with rfl|rfl <;> norm_num only [one_mul,neg_one_mul] at him ⊢ <;>
      linarith [(abs_le.mp ha).1,(abs_le.mp ha).2]
  · linarith

theorem strength_contour_rho_derivative {σ t : ℝ} (hσ : σ=1 ∨ σ=-1) (ht : 0≤t) :
    HasDerivAt (strengthContourRho σ)
      (((strengthContourRho σ t-1)/strengthContourRho σ t)*speed bankDerivativeTilt σ) t := by
  have hF := strength_contour_point_far hσ ht
  have he : exteriorAnalyticRho =ᶠ[𝓝 (strengthContourPoint σ t)] exteriorFarRho := by
    filter_upwards [exterior_far_domain_open.mem_nhds hF] with Y hY
    exact exterior_analytic_rho_far Y hY
  have hd := (exterior_far_derivative _ hF).congr_of_eventuallyEq he
  rw [←strength_contour_rho_far hσ ht] at hd
  have hp : HasDerivAt (fun z:ℂ => base 1 bankDerivativeHeight σ+speed bankDerivativeTilt σ*z)
      (speed bankDerivativeTilt σ) (t:ℂ) := by
    simpa only [mul_one] using ((hasDerivAt_id (t:ℂ)).const_mul (speed bankDerivativeTilt σ)).const_add (base 1 bankDerivativeHeight σ)
  exact (hd.comp (t:ℂ) hp).comp_ofReal

end RWZ
