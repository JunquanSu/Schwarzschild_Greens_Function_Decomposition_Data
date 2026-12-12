import RWZ.StaticHorizonComplexReal
import Mathlib.Algebra.Polynomial.EraseLead

namespace RWZ.StaticHorizonComplex
open Set Filter Polynomial ExteriorJost
open scoped Topology

theorem polynomial_degree (ell : ℕ) (hell : 2≤ell) : (polynomial ell).natDegree=ell+1 := by
  rw [polynomial,natDegree_map,staticRWHorizonPolynomial,static_rw_polynomial_degree]
  omega

theorem polynomial_leading (ell : ℕ) :
    (polynomial ell).leadingCoeff = (staticInfinityLeading ell:ℂ) := by
  rw [polynomial,leadingCoeff_map]
  rfl

theorem polynomial_derivative_degree (ell : ℕ) (hell : 2≤ell) :
    (polynomial ell).derivative.natDegree=ell := by
  apply natDegree_eq_of_degree_eq_some
  rw [degree_derivative_eq _ (by rw [polynomial_degree ell hell];omega),
    polynomial_degree ell hell,Nat.add_sub_cancel]

theorem polynomial_derivative_leading (ell : ℕ) (hell : 2≤ell) :
    (polynomial ell).derivative.leadingCoeff = ((ell:ℂ)+1)*(staticInfinityLeading ell:ℂ) := by
  rw [←coeff_natDegree,polynomial_derivative_degree ell hell,coeff_derivative,
    ←polynomial_degree ell hell,coeff_natDegree,polynomial_leading]
  ring

/-- Generic finite-polynomial leading limit, derived from the frozen low-degree
complex ratio-zero instrument; actual consumers supply degree and leading data. -/
theorem polynomial_ratio_limit (P : ℂ[X]) (hn : 0<P.natDegree)
    {α : Type*} {l : Filter α} {r : α → ℂ} (hr : ∀ a, r a≠0)
    (ht : Tendsto (fun a => ‖r a‖) l atTop) :
    Tendsto (fun a => P.eval (r a)/(r a)^P.natDegree) l (𝓝 P.leadingCoeff) := by
  have hlow : P.eraseLead.natDegree<P.natDegree := by
    rcases P.eraseLead_natDegree_lt_or_eraseLead_eq_zero with h|h
    · exact h
    · simpa only [h,natDegree_zero] using hn
  have hz := low_frequency_amplitude_complex_polynomial_ratio_zero P.eraseLead P.natDegree hlow 1 hr ht
  simp only [one_mul] at hz
  have h := hz.add_const P.leadingCoeff
  simp only [zero_add] at h
  apply h.congr'
  exact Eventually.of_forall (fun a => by
    dsimp only
    have he := congrArg (Polynomial.eval (r a)) P.eraseLead_add_C_mul_X_pow
    simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X] at he
    rw [←he,add_div,mul_div_cancel_right₀ _ (pow_ne_zero _ (hr a))])

theorem ray_domain {A : ℝ} (hA : 0<A) (σ t : ℝ) :
    exteriorRayPoint A 0 σ t ∈ exteriorAnalyticDomain := Or.inl
  (by simpa [exteriorRightHalfPlane,exterior_ray_re] using hA)

/-- Actual principal inverse on BOTH physical vertical rays, not an assumed bound. -/
theorem ray_rho_norm {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun t : ℝ => ‖exteriorAnalyticRho (exteriorRayPoint A 0 σ t)‖) atTop atTop :=
  low_frequency_amplitude_actual_ray_rho_norm hA hσ

theorem ray_rho_inverse {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun t : ℝ => (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))⁻¹) atTop (𝓝 (0:ℂ)) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [norm_inv] using tendsto_inv_atTop_zero.comp (ray_rho_norm hA hσ)

theorem ray_radial_speed {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun t : ℝ => (exteriorAnalyticRho (exteriorRayPoint A 0 σ t)-1)/
      exteriorAnalyticRho (exteriorRayPoint A 0 σ t)) atTop (𝓝 (1:ℂ)) := by
  have h := (tendsto_const_nhds (x:=(1:ℂ))).sub (ray_rho_inverse hA hσ)
  simp only [sub_zero] at h
  apply h.congr'
  exact Eventually.of_forall (fun t => by
    have hn := rho_nonzero (ray_domain hA σ t)
    field_simp [hn])

/-- Actual H0 leading coefficient on the vertical rays; no leading premise. -/
theorem ray_value_leading (ell : ℕ) (hell : 2≤ell) {A σ : ℝ}
    (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun t : ℝ => value ell (exteriorRayPoint A 0 σ t)/
      (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))^(ell+1)) atTop
        (𝓝 (staticInfinityLeading ell:ℂ)) := by
  simpa only [polynomial_degree ell hell,polynomial_leading,value] using
    polynomial_ratio_limit (polynomial ell) (by rw [polynomial_degree ell hell];omega)
      (fun t => rho_nonzero (ray_domain hA σ t)) (ray_rho_norm hA hσ)

theorem ray_first_leading (ell : ℕ) (hell : 2≤ell) {A σ : ℝ}
    (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun t : ℝ => first ell (exteriorRayPoint A 0 σ t)/
      (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))^ell) atTop
        (𝓝 (((ell:ℂ)+1)*(staticInfinityLeading ell:ℂ))) := by
  have hp := polynomial_ratio_limit (polynomial ell).derivative
    (by rw [polynomial_derivative_degree ell hell];omega)
    (fun t => rho_nonzero (ray_domain hA σ t)) (ray_rho_norm hA hσ)
  rw [polynomial_derivative_degree ell hell,polynomial_derivative_leading ell hell] at hp
  have h := hp.mul (ray_radial_speed hA hσ)
  rw [mul_one] at h
  apply h.congr'
  exact Eventually.of_forall (fun t => by dsimp [first];ring)

/-- The ordinary COMPLEX-Z derivative, not the t-tangent derivative. -/
theorem ray_ordinary_first_leading (ell : ℕ) (hell : 2≤ell) {A σ : ℝ}
    (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    Tendsto (fun t : ℝ => deriv (value ell) (exteriorRayPoint A 0 σ t)/
      (exteriorAnalyticRho (exteriorRayPoint A 0 σ t))^ell) atTop
        (𝓝 (((ell:ℂ)+1)*(staticInfinityLeading ell:ℂ))) := by
  apply (ray_first_leading ell hell hA hσ).congr'
  exact Eventually.of_forall (fun t => by
    dsimp only
    rw [(value_hasDeriv ell (ray_domain hA σ t)).deriv])

end RWZ.StaticHorizonComplex
#print axioms RWZ.StaticHorizonComplex.ray_ordinary_first_leading
