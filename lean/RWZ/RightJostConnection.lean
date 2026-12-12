import RWZ.RightJostBasisControls
import RWZ.HorizonStateBoundsCompanion

namespace RWZ.RightJost
open RWZ.ExteriorJost Set Filter Complex
open scoped Topology

theorem local_wronskian_constant {a f fp g gp : ℝ → ℂ}
    (hf : ∀ X>0, HasDerivAt f (fp X) X)
    (hfp : ∀ X>0, HasDerivAt fp (a X*f X) X)
    (hg : ∀ X>0, HasDerivAt g (gp X) X)
    (hgp : ∀ X>0, HasDerivAt gp (a X*g X) X)
    {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    RWZ.wronskian (f X) (fp X) (g X) (gp X) =
      RWZ.wronskian (f Y) (fp Y) (g Y) (gp Y) := by
  have hd (Z : ℝ) (hZ : 0 < Z) :
      HasDerivAt (fun t => RWZ.wronskian (f t) (fp t) (g t) (gp t)) 0 Z := by
    convert ((hf Z hZ).mul (hgp Z hZ)).sub ((hg Z hZ).mul (hfp Z hZ)) using 1
    dsimp [RWZ.wronskian]
    ring
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun _ hZ => (hd _ hZ).differentiableAt.differentiableWithinAt)
    (fun _ hZ => (hd _ hZ).deriv) hX hY

noncomputable def horizonValue (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (s : ℂ) : ℝ → ℂ :=
  canonicalHorizon (horizonArcExpansion p ell hell) s

theorem horizon_value_hasDerivAt (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (s : ℂ) (X : ℝ) :
    HasDerivAt (horizonValue p ell hell s) (deriv (horizonValue p ell hell s) X) X :=
  (continued_horizon_derivative (horizonArcExpansion p ell hell).continuous
    (horizonArcExpansion p ell hell).w (horizonExpansionAnchor (horizonArcExpansion p ell hell)) s X).differentiableAt.hasDerivAt

theorem horizon_value_ode (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (s : ℂ) (X : ℝ) :
    HasDerivAt (deriv (horizonValue p ell hell s))
      ((s^2+(physicalPotential p ell X:ℂ))*horizonValue p ell hell s X) X := by
  simpa only [horizon_state_bounds_expansion_potential] using
    canonical_horizon_ode (horizonArcExpansion p ell hell) s X

noncomputable def connectionA (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (σ : ℝ) (s : ℂ) : ℂ :=
  RWZ.wronskian (horizonValue p ell hell s 1) (deriv (horizonValue p ell hell s) 1)
    (value p ell σ s 1) (first p ell σ s 1)/(-2*s)

noncomputable def connectionB (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (σ : ℝ) (s : ℂ) : ℂ :=
  RWZ.wronskian (value p ell (-σ) (-s) 1) (first p ell (-σ) (-s) 1)
    (horizonValue p ell hell s 1) (deriv (horizonValue p ell hell s) 1)/(-2*s)

theorem connectionA_at (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) {X : ℝ} (hX : 0 < X) :
    connectionA p ell hell σ s =
      RWZ.wronskian (horizonValue p ell hell s X) (deriv (horizonValue p ell hell s) X)
        (value p ell σ s X) (first p ell σ s X)/(-2*s) := by
  unfold connectionA
  congr 1
  exact local_wronskian_constant (fun X _ => horizon_value_hasDerivAt p ell hell s X)
    (fun X _ => horizon_value_ode p ell hell s X)
    (fun _ hX => value_hasDerivAt p ell hell hσ hs hd hX)
    (fun _ hX => first_hasDerivAt p ell hell hσ hs hd hX) (by norm_num) hX

theorem connectionB_at (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) {X : ℝ} (hX : 0 < X) :
    connectionB p ell hell σ s =
      RWZ.wronskian (value p ell (-σ) (-s) X) (first p ell (-σ) (-s) X)
        (horizonValue p ell hell s X) (deriv (horizonValue p ell hell s) X)/(-2*s) := by
  have hdm : 0 ≤ (damping (-s) (-σ)).re := by rwa [opposite_damping]
  have hm (Y : ℝ) (hY : 0 < Y) : HasDerivAt (first p ell (-σ) (-s))
      ((s^2+(physicalPotential p ell Y:ℂ))*value p ell (-σ) (-s) Y) Y := by
    simpa only [neg_sq] using first_hasDerivAt p ell hell (opposite_direction hσ)
      (neg_ne_zero.mpr hs) hdm hY
  unfold connectionB
  congr 1
  exact local_wronskian_constant
    (fun _ hY => value_hasDerivAt p ell hell (opposite_direction hσ) (neg_ne_zero.mpr hs) hdm hY)
    hm (fun X _ => horizon_value_hasDerivAt p ell hell s X)
    (fun X _ => horizon_value_ode p ell hell s X) (by norm_num) hX

theorem cramer_state (D Dp U Up H Hp W : ℂ) (hW : W ≠ 0)
    (hw : RWZ.wronskian D Dp U Up = W) :
    H = (RWZ.wronskian H Hp U Up/W)*D+(RWZ.wronskian D Dp H Hp/W)*U ∧
    Hp = (RWZ.wronskian H Hp U Up/W)*Dp+(RWZ.wronskian D Dp H Hp/W)*Up := by
  constructor
  · field_simp [hW]
    dsimp [RWZ.wronskian] at hw ⊢
    linear_combination -H*hw
  · field_simp [hW]
    dsimp [RWZ.wronskian] at hw ⊢
    linear_combination -Hp*hw

theorem actual_connection (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) {X : ℝ} (hX : 0 < X) :
    horizonValue p ell hell s X =
      connectionA p ell hell σ s*value p ell (-σ) (-s) X+
      connectionB p ell hell σ s*value p ell σ s X ∧
    deriv (horizonValue p ell hell s) X =
      connectionA p ell hell σ s*first p ell (-σ) (-s) X+
      connectionB p ell hell σ s*first p ell σ s X := by
  rw [connectionA_at p ell hell hσ hs hd hX,connectionB_at p ell hell hσ hs hd hX]
  exact cramer_state _ _ _ _ _ _ _ (mul_ne_zero (by norm_num) hs)
    (basisW_eq p ell hell hσ hs hd hX)

end RWZ.RightJost
