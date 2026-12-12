import RWZ.SpecialFrequencyCOUniqueness
import RWZ.SpecialFrequencyCHExact
import RWZ.ContinuedUPSpace
import Mathlib.Topology.Algebra.Polynomial

/-! Actual ell2 AS outgoing rational candidate. Every coefficient is printed.
Candidate algebra is proved in the kernel, not imported from a CAS axiom.
Write v=1/(rho-1),u=1/rho. The polynomial below is the partial-fraction
form of P9(rho)/(rho*(rho-1)^8); P9 coefficients in ascending order are
{-1164765/524288,1941275/131072,-388255/8192,388255/4096,
 -132149/1024,31345/256,-80,275/8,-35/4,1}.
No candidate/bank identification is claimed by this module alone. -/
namespace RWZ
open Set Filter Polynomial
open scoped Topology
set_option maxHeartbeats 2000000

noncomputable def coP : Polynomial ℂ :=
  C 524288 + C 771549*X - C 574941*X^2 + C 378333*X^3 -
  C 212445*X^4 + C 97245*X^5 - C 33885*X^6 + C 7965*X^7 - C 945*X^8
noncomputable def coA : ℂ := -1164765/524288
noncomputable def coR (u v : ℂ) : ℂ := coA*u+coP.eval v/524288
noncomputable def coS (u v : ℂ) : ℂ :=
  coA*(u^3-u^2)-u*v*coP.derivative.eval v/524288
noncomputable def coT (u v : ℂ) : ℂ :=
  coA*(3*u^2-2*u)*(u^3-u^2) -
  ((u^3-u^2)*v-u^2*v)*coP.derivative.eval v/524288 +
  u^2*v^2*coP.derivative.derivative.eval v/524288

noncomputable def coFactor (u v : ℂ) : ℂ := (3*u/524288)*
  (2057464+19844*u-2077308*u^2-3066352*v-39688*u*v+1305759*u^2*v+
   3026664*v^2+3918*u*v^2-730818*u^2*v^2-2266080*v^3+21930*u*v^3+
   352485*u^2*v^3+1296600*v^4-23520*u*v^4-140040*u^2*v^4-
   542160*v^5+13140*u*v^5+42795*u^2*v^5+148680*v^6-4230*u*v^6-
   8910*u^2*v^6-20160*v^7+630*u*v^7+945*u^2*v^7)

theorem co_polynomial_equation (u v : ℂ) :
    coT u v+8*coS u v-(6*u^2-9*u^3+3*u^4)*coR u v =
      coFactor u v*(u*v-v+u) := by
  norm_num [coT,coS,coR,coA,coP,coFactor,Polynomial.derivative_add,
    Polynomial.derivative_sub,Polynomial.derivative_mul,Polynomial.derivative_pow,
    Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow]
  <;> ring

/-- The actual rational-envelope equation, not an equation premise. -/
theorem co_rational_equation (r : ℂ) (hr : r ≠ 0) (hr1 : r-1 ≠ 0) :
    coT r⁻¹ (r-1)⁻¹ + 8*coS r⁻¹ (r-1)⁻¹ =
      complexRWPotential 6 r*coR r⁻¹ (r-1)⁻¹ := by
  have hrel : r⁻¹*(r-1)⁻¹-(r-1)⁻¹+r⁻¹ = 0 := by
    field_simp
    <;> ring
  have hq : complexRWPotential 6 r = 6*r⁻¹^2-9*r⁻¹^3+3*r⁻¹^4 := by
    dsimp [complexRWPotential]
    field_simp
    <;> ring
  have hp := co_polynomial_equation r⁻¹ (r-1)⁻¹
  rw [hrel,mul_zero,←hq] at hp
  exact sub_eq_zero.mp hp

 theorem co_envelope_derivative {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] [IsScalarTower 𝕜 ℂ ℂ] {f g : 𝕜 → ℂ} {x : 𝕜} {u v : ℂ}
    (hf : HasDerivAt f (u^3-u^2) x) (hg : HasDerivAt g (-u*v) x)
    (hu : f x = u) (hv : g x = v) :
    HasDerivAt (fun y => coR (f y) (g y)) (coS u v) x := by
  have hp := (coP.hasDerivAt (g x)).scomp x hg
  convert ((hf.const_mul coA).add (hp.div_const 524288)) using 1
  dsimp [coS]
  rw [hv]
  ring

theorem co_envelope_second {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] [IsScalarTower 𝕜 ℂ ℂ] {f g : 𝕜 → ℂ} {x : 𝕜} {u v : ℂ}
    (hf : HasDerivAt f (u^3-u^2) x) (hg : HasDerivAt g (-u*v) x)
    (hu : f x = u) (hv : g x = v) :
    HasDerivAt (fun y => coS (f y) (g y)) (coT u v) x := by
  have hp := (coP.derivative.hasDerivAt (g x)).scomp x hg
  have h2 := hf.mul hf
  have h3 := h2.mul hf
  convert ((h3.sub h2).const_mul coA).sub
    ((((hf.mul hg).mul hp).div_const 524288)) using 1
  · funext y
    dsimp [coS,Function.comp_def]
    ring
  · dsimp [coT,Function.comp_def]
    rw [hu,hv]
    ring

noncomputable def coU (X : ℂ) : ℂ :=
  Complex.exp (4*X)*coR (exteriorComplexRho X)⁻¹ (exteriorComplexRho X-1)⁻¹
noncomputable def coUPrime (X : ℂ) : ℂ :=
  Complex.exp (4*X)*(4*coR (exteriorComplexRho X)⁻¹ (exteriorComplexRho X-1)⁻¹ +
    coS (exteriorComplexRho X)⁻¹ (exteriorComplexRho X-1)⁻¹)

theorem co_inverse_derivatives {X : ℂ} (hX : 0 < X.re) :
    HasDerivAt (fun Y => (exteriorComplexRho Y)⁻¹)
      ((exteriorComplexRho X)⁻¹^3-(exteriorComplexRho X)⁻¹^2) X ∧
    HasDerivAt (fun Y => (exteriorComplexRho Y-1)⁻¹)
      (-(exteriorComplexRho X)⁻¹*(exteriorComplexRho X-1)⁻¹) X := by
  have h := exterior_complex_inverse X hX
  have hn := exterior_slit_rho_ne_zero h.1
  have h1 := Complex.slitPlane_ne_zero h.1
  constructor
  · convert (exterior_complex_derivative X hX).inv hn using 1
    field_simp
    <;> ring
  · convert ((exterior_complex_derivative X hX).sub_const 1).inv h1 using 1
    field_simp
    <;> ring

theorem co_u_derivative {X : ℂ} (hX : 0 < X.re) : HasDerivAt coU (coUPrime X) X := by
  have hi := co_inverse_derivatives hX
  have hr := co_envelope_derivative hi.1 hi.2 rfl rfl
  have he := ((hasDerivAt_id X).const_mul (4:ℂ)).cexp
  convert he.mul hr using 1
  dsimp [coUPrime]; ring

theorem co_u_prime_derivative {X : ℂ} (hX : 0 < X.re) :
    HasDerivAt coUPrime ((16+exteriorPotential .axial 2 X)*coU X) X := by
  have hi := co_inverse_derivatives hX
  have hr := co_envelope_derivative hi.1 hi.2 rfl rfl
  have hs := co_envelope_second hi.1 hi.2 rfl rfl
  have he := ((hasDerivAt_id X).const_mul (4:ℂ)).cexp
  convert he.mul ((hr.const_mul 4).add hs) using 1
  have hn := exterior_complex_inverse X hX
  have hq := co_rational_equation _ (exterior_slit_rho_ne_zero hn.1)
    (Complex.slitPlane_ne_zero hn.1)
  have hpot : exteriorPotential .axial 2 X = complexRWPotential 6 (exteriorComplexRho X) := by
    rw [exteriorPotential,exterior_analytic_rho_right X hX]
    norm_num [exteriorRadialQ,multipoleL]
  dsimp [coU]
  rw [hpot]
  linear_combination -(Complex.exp (4*X))*hq

end RWZ
#print axioms RWZ.co_u_prime_derivative
