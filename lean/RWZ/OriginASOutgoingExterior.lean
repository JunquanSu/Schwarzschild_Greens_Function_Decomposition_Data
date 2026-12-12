import RWZ.OriginASOutgoingRadial

namespace RWZ
open Real Complex Set Filter Metric Polynomial
open scoped Topology

/-- Exact exterior identity of the meromorphic radial formula with the
actual selected AS wave; no exterior inverse is reset behind its domain. -/
theorem origin_as_outgoing_exterior_value (ell : ℕ) (hell : 2≤ell)
    {X : ℂ} (hX : 0<X.re) :
    originASOutgoingRadial ell (exteriorComplexRho X)=asOutgoingU ell X := by
  let ρ := exteriorComplexRho X
  have hi := exterior_complex_inverse X hX
  have h0 : ρ≠0 := exterior_slit_rho_ne_zero hi.1
  have ht : ρ-1≠0 := Complex.slitPlane_ne_zero hi.1
  have hm : (originASOutgoingExponent ell:ℂ)=(darbouxGamma (multipoleL ell):ℂ) :=
    by exact_mod_cast origin_as_outgoing_exponent ell
  have he : Complex.exp ((darbouxGamma (multipoleL ell):ℂ)*X)=
      Complex.exp ((darbouxGamma (multipoleL ell):ℂ)*ρ)*(ρ-1)^originASOutgoingExponent ell := by
    rw [←hi.2]
    change Complex.exp ((darbouxGamma (multipoleL ell):ℂ)*(ρ+Complex.log (ρ-1)))=_
    rw [mul_add,Complex.exp_add,←hm,Complex.exp_nat_mul (Complex.log (ρ-1)),Complex.exp_log ht]
  rw [asOutgoingU,as_outgoing_reflection _ _ (as_actual_index_ge_two ell hell) _ h0 ht,he]
  change originASOutgoingNumerator ell ρ/ρ=_
  dsimp [originASOutgoingNumerator,originASOutgoingPolynomial]
  have hpN : (ρ-1)^removableASIndex ell=((ρ-1)^originASOutgoingExponent ell)^2 := by
    rw [origin_as_outgoing_double_exponent,Nat.mul_comm 2 _,pow_mul]
  rw [hpN]
  field_simp [ht,h0]
  ring

theorem origin_as_outgoing_actual_up_value (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ=-1) {X : ℂ} (hX : 0<X.re) :
    originASOutgoingRadial ell (exteriorComplexRho X)=
      ExteriorJost.spatialJost .axial ell σ (-(darbouxGamma (multipoleL ell):ℂ)) X := by
  exact (origin_as_outgoing_exterior_value ell hell hX).trans
    (congrArg Prod.fst (as_outgoing_actual_spatial_state ell hell hσ hX)).symm

end RWZ
