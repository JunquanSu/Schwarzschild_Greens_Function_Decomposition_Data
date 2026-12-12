import RWZ.SpecialFrequencyCOBanks

namespace RWZ
open Set Filter MeasureTheory Polynomial
open scoped Topology
set_option maxHeartbeats 2000000

noncomputable def coRealU (X : ℝ) : ℂ :=
  Complex.exp (4*(X:ℂ))*coR (exteriorRho X:ℂ)⁻¹ ((exteriorRho X:ℂ)-1)⁻¹
noncomputable def coRealPrime (X : ℝ) : ℂ :=
  Complex.exp (4*(X:ℂ))*(4*coR (exteriorRho X:ℂ)⁻¹ ((exteriorRho X:ℂ)-1)⁻¹+
    coS (exteriorRho X:ℂ)⁻¹ ((exteriorRho X:ℂ)-1)⁻¹)

noncomputable def coNumerator : Polynomial ℂ :=
  C (-1164765/524288)+C (1941275/131072)*X-C (388255/8192)*X^2+
  C (388255/4096)*X^3-C (132149/1024)*X^4+C (31345/256)*X^5-
  C 80*X^6+C (275/8)*X^7-C (35/4)*X^8+X^9

noncomputable def coReverse : Polynomial ℂ :=
  C 524288*X^8+C 771549*X^7-C 574941*X^6+C 378333*X^5-
  C 212445*X^4+C 97245*X^3-C 33885*X^2+C 7965*X-C 945

theorem co_v_power {v w : ℂ} (hv : v*w=1) (n : ℕ) (hn : n ≤ 8) :
    v^n*w^8 = w^(8-n) := by
  calc
    _ = (v*w)^n*w^(8-n) := by rw [mul_pow,mul_assoc,←pow_add,Nat.add_sub_of_le hn]
    _ = _ := by rw [hv]; simp

theorem co_p_reverse {v w : ℂ} (hv : v*w=1) : coP.eval v*w^8 = coReverse.eval w := by
  simp only [coP,coReverse,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X,add_mul,sub_mul,mul_assoc]
  rw [show v*w^8 = w^7 by simpa using co_v_power hv 1 (by omega),
    co_v_power hv 2 (by omega),co_v_power hv 3 (by omega),co_v_power hv 4 (by omega),
    co_v_power hv 5 (by omega),co_v_power hv 6 (by omega),co_v_power hv 7 (by omega),
    co_v_power hv 8 (by omega)]
  norm_num
  <;> ring

theorem co_numerator_identity (r : ℂ) (hr : r ≠ 0) (h1 : r-1 ≠ 0) :
    coR r⁻¹ (r-1)⁻¹ = coNumerator.eval r/(r*(r-1)^8) := by
  have hp := co_p_reverse (inv_mul_cancel₀ h1)
  have he : coNumerator.eval r = coA*(r-1)^8+r*coReverse.eval (r-1)/524288 := by
    norm_num [coNumerator,coReverse,coA]
    <;> ring
  apply (eq_div_iff (mul_ne_zero hr (pow_ne_zero _ h1))).mpr
  dsimp [coR]
  calc
    _ = coA*(r⁻¹*r)*(r-1)^8 + r*(coP.eval (r-1)⁻¹*(r-1)^8)/524288 := by ring
    _ = _ := by rw [inv_mul_cancel₀ hr,hp,he]; ring

theorem co_real_inverse_derivatives (X : ℝ) :
    HasDerivAt (fun Y => (exteriorRho Y:ℂ)⁻¹)
      ((exteriorRho X:ℂ)⁻¹^3-(exteriorRho X:ℂ)⁻¹^2) X ∧
    HasDerivAt (fun Y => ((exteriorRho Y:ℂ)-1)⁻¹)
      (-(exteriorRho X:ℂ)⁻¹*((exteriorRho X:ℂ)-1)⁻¹) X := by
  have hr : exteriorRho X ≠ 0 := by have := exterior_rho_gt_one X; linarith
  have h1 : exteriorRho X-1 ≠ 0 := by have := exterior_rho_gt_one X; linarith
  have hn : (exteriorRho X:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hc1 : (exteriorRho X:ℂ)-1 ≠ 0 := by exact_mod_cast h1
  have hh := exterior_rho_derivative X
  constructor
  · convert ((hh.inv hr).ofReal_comp) using 1
    · funext Y; push_cast; rfl
    · push_cast
      field_simp [hn,hc1]
      <;> ring
  · convert (((hh.sub_const 1).inv h1).ofReal_comp) using 1
    · funext Y; push_cast; rfl
    · push_cast
      field_simp [hn,hc1]
      <;> ring

theorem co_real_derivative (X : ℝ) : HasDerivAt coRealU (coRealPrime X) X := by
  have hi := co_real_inverse_derivatives X
  have hr := co_envelope_derivative hi.1 hi.2 rfl rfl
  have he := (((hasDerivAt_id (X:ℂ)).const_mul (4:ℂ)).cexp).comp_ofReal
  convert he.mul hr using 1
  dsimp [coRealPrime]; ring

theorem co_real_prime_derivative (X : ℝ) :
    HasDerivAt coRealPrime ((16+(physicalRW 6 X:ℂ))*coRealU X) X := by
  have hi := co_real_inverse_derivatives X
  have hr := co_envelope_derivative hi.1 hi.2 rfl rfl
  have hs := co_envelope_second hi.1 hi.2 rfl rfl
  have he := (((hasDerivAt_id (X:ℂ)).const_mul (4:ℂ)).cexp).comp_ofReal
  convert he.mul ((hr.const_mul 4).add hs) using 1
  have hn : (exteriorRho X:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by have := exterior_rho_gt_one X; linarith)
  have h1 : (exteriorRho X:ℂ)-1 ≠ 0 := by
    exact_mod_cast (by have := exterior_rho_gt_one X; linarith : exteriorRho X-1 ≠ 0)
  have hq := co_rational_equation _ hn h1
  have hp : (physicalRW 6 X:ℂ) = complexRWPotential 6 (exteriorRho X:ℂ) := by
    dsimp [physicalRW,rwPotential,exteriorZ,complexRWPotential]
    push_cast
    field_simp [hn]
    <;> ring
    <;> simp_all
  rw [hp]
  dsimp [coRealU]
  linear_combination -(Complex.exp (4*(X:ℂ)))*hq

theorem co_real_complex (X : ℝ) : coRealU X = coU (X:ℂ) ∧ coRealPrime X = coUPrime (X:ℂ) := by
  simp [coRealU,coRealPrime,coU,coUPrime,exterior_complex_real]

/-- Consume Locke's actual finite-state extension; do not define another
continued family. Both closed banks agree globally in this ell2 AS case. -/
theorem co_actual_global_state {σ : ℝ} (hσ : σ=1 ∨ σ=-1) (X : ℝ) :
    ContinuedUP.state .axial 2 σ (-4) X = (coRealU X,coRealPrime X) := by
  have hs := co_actual_vertical_state (by norm_num : (0:ℝ)<1) hσ 0
  have hpoint : exteriorRayPoint 1 0 σ 0 = (1:ℂ) := by simp [exteriorRayPoint]
  rw [hpoint] at hs
  have hseed : (ExteriorJost.outgoingJost .axial 2 1 σ (-4) 0,
      ExteriorJost.outgoingPrime .axial 2 1 σ (-4) 0) = (coRealU 1,deriv coRealU 1) := by
    rw [←hs,(co_real_derivative 1).deriv]
    exact Prod.ext (by simpa using (co_real_complex 1).1.symm)
      (by simpa using (co_real_complex 1).2.symm)
  change physicalRadialPropagator (physicalPotential .axial 2) (-4) 1 X _ = _
  rw [hseed]
  have hV : physicalPotential .axial 2 = physicalRW 6 := by
    funext Y
    norm_num [physicalPotential,multipoleL]
  rw [hV]
  have he := physical_radial_propagator_reproduces (physical_rw_continuous 6) (-4) 1
    (fun Y => (co_real_derivative Y).differentiableAt.hasDerivAt)
    (by
      have hd : deriv coRealU = coRealPrime := funext (fun Y => (co_real_derivative Y).deriv)
      rw [hd]
      intro Y
      convert co_real_prime_derivative Y using 1 <;> norm_num) X
  simpa only [(co_real_derivative X).deriv] using he

end RWZ
#print axioms RWZ.co_actual_global_state
