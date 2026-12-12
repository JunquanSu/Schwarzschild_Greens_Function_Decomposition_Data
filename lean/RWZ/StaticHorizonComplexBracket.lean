import RWZ.StaticHorizonComplexLeading

namespace RWZ.StaticHorizonComplex
open Set Filter Polynomial ExteriorJost
open scoped Topology

/-- The comparison monomial; actual c_l will be supplied without a normalization premise. -/
noncomputable def model (ell : ℕ) (C : ℂ) (Z : ℂ) : ℂ :=
  C/(exteriorAnalyticRho Z)^ell

noncomputable def modelFirst (ell : ℕ) (C : ℂ) (Z : ℂ) : ℂ :=
  -(ell:ℂ)*C*((exteriorAnalyticRho Z-1)/exteriorAnalyticRho Z)/
    (exteriorAnalyticRho Z)^(ell+1)

theorem model_derivative_algebra (ell : ℕ) (hell : 2≤ell) (r v C : ℂ) (hr : r≠0) :
    C*(-((ell:ℂ)*r^(ell-1)*v)/(r^ell)^2) = -(ell:ℂ)*C*v/r^(ell+1) := by
  rw [pow_sub₀ r hr (by omega : 1≤ell),pow_one]
  simp only [pow_succ]
  field_simp [hr]
  ring

theorem model_hasDeriv (ell : ℕ) (hell : 2≤ell) (C : ℂ) {Z : ℂ}
    (hZ : Z∈exteriorAnalyticDomain) : HasDerivAt (model ell C) (modelFirst ell C Z) Z := by
  have hd := (((rho_hasDeriv hZ).pow ell).inv (pow_ne_zero ell (rho_nonzero hZ))).const_mul C
  apply hd.congr_deriv
  exact model_derivative_algebra ell hell (exteriorAnalyticRho Z)
    ((exteriorAnalyticRho Z-1)/exteriorAnalyticRho Z) C (rho_nonzero hZ)

/-- Ordinary complex-Z Wronskian with the explicit decaying monomial. -/
noncomputable def bracket (ell : ℕ) (C : ℂ) (Z : ℂ) : ℂ :=
  value ell Z*deriv (model ell C) Z-model ell C Z*deriv (value ell) Z

/-- Exact finite formula, not only a limit or an assumed leading estimate. -/
theorem bracket_formula (ell : ℕ) (hell : 2≤ell) (C : ℂ) {Z : ℂ}
    (hZ : Z∈exteriorAnalyticDomain) :
    bracket ell C Z = -C*((ell:ℂ)*((exteriorAnalyticRho Z-1)/exteriorAnalyticRho Z)*
      (value ell Z/(exteriorAnalyticRho Z)^(ell+1))+
      first ell Z/(exteriorAnalyticRho Z)^ell) := by
  unfold bracket
  rw [(model_hasDeriv ell hell C hZ).deriv,(value_hasDeriv ell hZ).deriv]
  dsimp [modelFirst,model]
  ring

theorem ray_bracket_limit (ell : ℕ) (hell : 2≤ell) (C : ℂ) {A σ : ℝ}
    (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun t : ℝ => bracket ell C (exteriorRayPoint A 0 σ t)) atTop
      (𝓝 (-(staticInfinityNormalization ell:ℂ)*C)) := by
  have h := (((ray_radial_speed hA hσ).mul (ray_value_leading ell hell hA hσ)).const_mul
    (ell:ℂ) |>.add (ray_first_leading ell hell hA hσ)).const_mul (-C)
  have he : -C*((ell:ℂ)*(1*(staticInfinityLeading ell:ℂ))+
      ((ell:ℂ)+1)*(staticInfinityLeading ell:ℂ)) = -(staticInfinityNormalization ell:ℂ)*C := by
    unfold staticInfinityNormalization
    push_cast
    ring
  rw [he] at h
  apply h.congr'
  exact Eventually.of_forall (fun t => by
    dsimp only
    rw [bracket_formula ell hell C (ray_domain hA σ t)]
    ring)

/-- Actual comparison with c_l=(2ell-1)!!; no candidate leading/normalization input. -/
theorem actual_ray_bracket_limit (ell : ℕ) (hell : 2≤ell) {A σ : ℝ}
    (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun t : ℝ => value ell (exteriorRayPoint A 0 σ t)*
      deriv (model ell (lowFrequencyActualUPConstant ell)) (exteriorRayPoint A 0 σ t)-
      model ell (lowFrequencyActualUPConstant ell) (exteriorRayPoint A 0 σ t)*
        deriv (value ell) (exteriorRayPoint A 0 σ t)) atTop
      (𝓝 (-(staticInfinityNormalization ell:ℂ)*lowFrequencyActualUPConstant ell)) :=
  ray_bracket_limit ell hell (lowFrequencyActualUPConstant ell) hA hσ

theorem actual_bracket_constant_nonzero (ell : ℕ) :
    -(staticInfinityNormalization ell:ℂ)*lowFrequencyActualUPConstant ell≠0 := by
  apply mul_ne_zero
  · exact neg_ne_zero.mpr (by exact_mod_cast (static_infinity_normalization_positive ell).ne')
  · change (Nat.doubleFactorial (2*ell-1):ℂ)≠0
    exact_mod_cast (Nat.doubleFactorial_pos (2*ell-1)).ne'

end RWZ.StaticHorizonComplex
#print axioms RWZ.StaticHorizonComplex.actual_ray_bracket_limit
