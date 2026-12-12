import RWZ.RegularizedIncidenceQuadrantDefinition
import RWZ.PhysicalIncidenceDiskBounds

namespace RWZ.RegularizedIncidenceQuadrant
open Set Filter Complex Real ExteriorJost PhysicalIncidenceProjector
open scoped Topology

theorem factor_norm_le_two {s : ℂ} (hs : s.im ≤ 0) : ‖factor s‖ ≤ 2 := by
  have he : ‖Complex.exp (-4*(Real.pi:ℂ)*I*s)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    have hid : (-4*(Real.pi:ℂ)*I*s).re=4*Real.pi*s.im := by simp [Complex.mul_re,Complex.mul_im]
    rw [hid]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hs
  exact (norm_sub_le (1:ℂ) _).trans (by rw [norm_one]; linarith)

theorem actual_pairing (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℂ} (hs : s ≠ 0) : PhysicalIncidence.Ainc p ell hell 1 s=
      (canonicalHorizon (horizonArcExpansion p ell hell) s 0*(ContinuedUP.first p ell 1 s 0/(-s))+
       (deriv (canonicalHorizon (horizonArcExpansion p ell hell) s) 0/s)*ContinuedUP.value p ell 1 s 0)/2 := by
  rw [PhysicalIncidence.Ainc_at p ell hell 1 s 0,PhysicalIncidence.incoming_eq_old_horizon]
  cases p <;> dsimp only [RightJost.horizonValue,horizonArcExpansion,RWZ.wronskian]
  all_goals field_simp [hs]; ring

end RWZ.RegularizedIncidenceQuadrant
