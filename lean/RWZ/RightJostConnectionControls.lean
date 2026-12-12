import RWZ.RightJostConnectionPhysical

namespace RWZ.RightJost
open RWZ.ExteriorJost GreenKernel Set Filter Complex
open scoped Topology

theorem direct_source_jump (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) {Y : ℝ} (hY : 0 < Y) :
    derivWithin (fun X => directSplit p ell σ s X Y) (Ici Y) Y-
      derivWithin (fun X => directSplit p ell σ s X Y) (Iic Y) Y = 1 := by
  have hdm : 0 ≤ (damping (-s) (-σ)).re := by rwa [opposite_damping]
  change derivWithin (fun X => kernel (value p ell (-σ) (-s)) (value p ell σ s) (-2*s) X Y) _ _ -
    derivWithin (fun X => kernel (value p ell (-σ) (-s)) (value p ell σ s) (-2*s) X Y) _ _ = 1
  rw [kernel_derivWithin_right _ (value_hasDerivAt p ell hell hσ hs hd hY),
    kernel_derivWithin_left _ (value_hasDerivAt p ell hell (opposite_direction hσ)
      (neg_ne_zero.mpr hs) hdm hY),←sub_div]
  exact source_coefficient p ell hell hσ hs hd hY

theorem reflected_source_jump_zero (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) {Y : ℝ} (hY : 0 < Y) :
    derivWithin (fun X => reflectedSplit p ell hell σ s X Y) (Ici Y) Y-
      derivWithin (fun X => reflectedSplit p ell hell σ s X Y) (Iic Y) Y = 0 := by
  have hc := ((((value_hasDerivAt p ell hell hσ hs hd hY).const_mul
    (connectionB p ell hell σ s/connectionA p ell hell σ s)).mul_const
      (value p ell σ s Y)).div_const (-2*s))
  change derivWithin (fun X =>
      (connectionB p ell hell σ s/connectionA p ell hell σ s)*value p ell σ s X*value p ell σ s Y/(-2*s)) _ _ -
    derivWithin (fun X =>
      (connectionB p ell hell σ s/connectionA p ell hell σ s)*value p ell σ s X*value p ell σ s Y/(-2*s)) _ _ = 0
  rw [hc.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici Y Y (by simp)),
    hc.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic Y Y (by simp)),sub_self]

theorem control_actual_split (p : Parity) :
    upperPhysicalKernel p 2 (by decide) (1-Complex.I) (by norm_num) 2 1 =
      directSplit p 2 1 (1-Complex.I) 2 1+
        reflectedSplit p 2 (by decide) 1 (1-Complex.I) 2 1 := by
  exact physical_split p 2 (by decide) (Or.inl rfl) (by norm_num)
    (by norm_num [damping,speed,Complex.mul_re]) (by norm_num) (by norm_num)

theorem control_wrong_cramer_sign :
    (RWZ.wronskian (3:ℂ) 1 (1/2) (-1/2)/(-2))*2-
      (RWZ.wronskian (2:ℂ) 2 3 1/(-2))*(1/2) ≠ 3 := by
  norm_num [RWZ.wronskian]

end RWZ.RightJost

#print axioms RWZ.RightJost.physical_split
#print axioms RWZ.RightJost.direct_source_jump
#print axioms RWZ.RightJost.reflected_source_jump_zero
