import RWZ.RightJostBasis

namespace RWZ.RightJost
open RWZ.ExteriorJost Complex

theorem source_coefficient (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) {Y : ℝ} (hY : 0 < Y) :
    (value p ell (-σ) (-s) Y*first p ell σ s Y -
      first p ell (-σ) (-s) Y*value p ell σ s Y)/(-2*s) = 1 := by
  have hw := basisW_eq p ell hell hσ hs hd hY
  change value p ell (-σ) (-s) Y*first p ell σ s Y -
    value p ell σ s Y*first p ell (-σ) (-s) Y = -2*s at hw
  rw [mul_comm (first p ell (-σ) (-s) Y),hw]
  exact div_self (mul_ne_zero (by norm_num) hs)

theorem reversed_wronskian (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) {X : ℝ} (hX : 0 < X) :
    RWZ.wronskian (value p ell σ s X) (first p ell σ s X)
      (value p ell (-σ) (-s) X) (first p ell (-σ) (-s) X) = 2*s := by
  have hw := basisW_eq p ell hell hσ hs hd hX
  dsimp [basisW,RWZ.wronskian] at hw ⊢
  linear_combination -hw

theorem control_actual_sample : basisW .axial 2 1 (1-Complex.I) 1 = -2+2*Complex.I := by
  have hs : (1-Complex.I:ℂ) ≠ 0 := by intro h; have := congrArg Complex.re h; norm_num at this
  have hd : 0 ≤ (damping (1-Complex.I) 1).re := by norm_num [damping,speed,Complex.mul_re]
  convert basisW_eq .axial 2 (by decide) (Or.inl rfl) hs hd (by norm_num : (0:ℝ) < 1) using 1
  ring

theorem control_rejects_actual_W_sign : basisW .axial 2 1 (1-Complex.I) 1 ≠ 2-2*Complex.I := by
  rw [control_actual_sample]
  intro h
  have := congrArg Complex.re h
  norm_num at this

theorem control_reciprocal_frame :
    RWZ.wronskian (2:ℂ) 2 (1/2) (-1/2) = -2 ∧
      RWZ.wronskian (2:ℂ) 2 (1/2) (-1/2)/(-2) = 1 := by
  norm_num [RWZ.wronskian]

end RWZ.RightJost

#print axioms RWZ.RightJost.basisW_eq
#print axioms RWZ.RightJost.source_coefficient
#print axioms RWZ.RightJost.control_rejects_actual_W_sign
