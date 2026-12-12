import RWZ.NonLatticeCutPoleIncidencePhase
namespace RWZ.NonLatticeCutPole.RealRate
open Complex OriginRadialLog
theorem actual_generic_regular_eigenline (ell : ℕ) (hell : 2≤ell) {β : ℝ}
    (hβ : 0<β) (hn : NonLattice (β/2)) :
    ∃δ : ℝ,0<δ ∧ ∀r : ℂ,‖r‖ < δ → r ∈ Complex.slitPlane → ∀a b : ℂ,
      RWZ.wronskian
        (a*originRegularPhysical (multipoleL ell) (nu β) r+
          b*basisValue (multipoleL ell) (nu β) (upperPrimitive (multipoleL ell) (nu β)) r)
        (a*originRegularXState (multipoleL ell) (nu β) r+
          b*basisFirst (multipoleL ell) (nu β) (upperPrimitive (multipoleL ell) (nu β)) r)
        (a*originRegularPhysical (multipoleL ell) (nu β) r+
          b*basisValue (multipoleL ell) (nu β) (lowerPrimitive (multipoleL ell) (nu β)) r)
        (a*originRegularXState (multipoleL ell) (nu β) r+
          b*basisFirst (multipoleL ell) (nu β) (lowerPrimitive (multipoleL ell) (nu β)) r)=0 ↔ b=0 := by
  obtain ⟨δ,hδ,hlocal⟩ := actual_local_disk (multipoleL ell) (nu β)
  have hc : (2*(Real.pi:ℂ)*Complex.I)*miracleJet (regularizer (multipoleL ell) (nu β)) 4≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) (by simpa [nu,Complex.ofReal_div] using actual_origin_log_nonzero ell hell (show 0<β/2 by linarith) hn)
  refine ⟨δ,hδ,fun r hr hs a b=>?_⟩
  rw [actual_branch_determinant _ _ (Complex.slitPlane_ne_zero hs) (hlocal r hr).2.1 a b]
  simp [hc]

end RWZ.NonLatticeCutPole.RealRate
