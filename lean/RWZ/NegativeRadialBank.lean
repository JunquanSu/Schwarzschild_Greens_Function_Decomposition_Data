import RWZ.NegativeRadialBankIdentification

namespace RWZ.NegativeRadialBank
open Set Filter Complex ExteriorJost
open scoped Topology

/-- BOTH prescribed physical UP banks are identified with the SAME
constructed negative-radial RW field on their actual vertical tails.
This is not the horizon-companion/source-W nonvanishing statement. -/
theorem actual_RW_bank_negative_radial_identification (ell : ℕ) (hell : 2≤ell)
    {N : ℕ} (hN : 0<N) {A σ : ℝ} (hA : 0<A) (hσ : σ=1 ∨ σ= -1) :
    ∃T : ℝ,∀t>T,
      spatialJost .axial ell σ (frequency N) (exteriorRayPoint A 0 σ t)=
        bankFactor N σ*NegativeRadialContinuation.value (multipoleL ell) N (rayRho A σ t) ∧
      deriv (spatialJost .axial ell σ (frequency N)) (exteriorRayPoint A 0 σ t)=
        bankFactor N σ*NegativeRadialContinuation.first (multipoleL ell) N (rayRho A σ t) :=
  actual_spatial_bank_tail_rows ell hell hN hA hσ

end RWZ.NegativeRadialBank
