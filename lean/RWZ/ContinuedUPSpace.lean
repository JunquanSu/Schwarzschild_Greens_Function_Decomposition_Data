import RWZ.ContinuedUP

namespace RWZ.ContinuedUP
open Set Filter MeasureTheory GreenKernel ExteriorJost
open scoped Topology

/-- Finite initial-value uniqueness on X>0 from BOTH rows at X=1.
No endpoint condition, growing-mode uniqueness or W conclusion is input. -/
theorem initial_unique_right {A f fp g gp : ℝ → ℂ} (hA : Continuous A)
    (hf : ∀ X>0, HasDerivAt f (fp X) X)
    (hfp : ∀ X>0, HasDerivAt fp (A X*f X) X)
    (hg : ∀ X>0, HasDerivAt g (gp X) X)
    (hgp : ∀ X>0, HasDerivAt gp (A X*g X) X)
    (h0 : f 1 = g 1) (h1 : fp 1 = gp 1) {X : ℝ} (hX : 0 < X) :
    (f X,fp X) = (g X,gp X) := by
  let F : ℝ → ℂ × ℂ := fun Y => (f Y,fp Y)
  let G : ℝ → ℂ × ℂ := fun Y => (g Y,gp Y)
  let v : ℝ → (ℂ × ℂ) → (ℂ × ℂ) := fun Y u => (u.2,A Y*u.1)
  let B := max X 1+1
  have hB1 : 1 < B := by dsimp [B]; linarith [le_max_right X 1]
  have hBX : X < B := by dsimp [B]; linarith [le_max_left X 1]
  obtain ⟨K,hK⟩ := isCompact_Icc.bddAbove_image (hA.norm.continuousOn (s:=Icc 0 B))
  have hv : ∀ Y ∈ Ioo 0 B, LipschitzOnWith ⟨1+max K 0,by positivity⟩ (v Y) univ := by
    intro Y hY
    have hb : ‖A Y‖ ≤ K := hK (mem_image_of_mem (fun Y => ‖A Y‖) (Ioo_subset_Icc_self hY))
    exact (complex_horizon_linear_lipschitz (le_max_right K 0) (hb.trans (le_max_left K 0))).lipschitzOnWith
  have hF (Y : ℝ) (hY : Y ∈ Ioo 0 B) : HasDerivAt F (v Y (F Y)) Y :=
    (hf Y hY.1).prodMk (hfp Y hY.1)
  have hG (Y : ℝ) (hY : Y ∈ Ioo 0 B) : HasDerivAt G (v Y (G Y)) Y :=
    (hg Y hY.1).prodMk (hgp Y hY.1)
  exact ODE_solution_unique_of_mem_Ioo hv (show (1:ℝ) ∈ Ioo 0 B from ⟨by norm_num,hB1⟩)
    (fun Y hY => ⟨hF Y hY,mem_univ _⟩) (fun Y hY => ⟨hG Y hY,mem_univ _⟩)
    (Prod.ext h0 h1) (show X ∈ Ioo 0 B from ⟨hX,hBX⟩)

/-- The global real extension is exactly the SAME actual spatial Jost
state on its positive real domain, including its spatial derivative row. -/
theorem state_eq_spatial (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) {X : ℝ} (hX : 0 < X) :
    state p ell σ s X = (RightJost.value p ell σ s X,RightJost.first p ell σ s X) := by
  have hi := (state_initial p ell σ s).trans (seed_eq_spatial p ell hell hσ hs hd)
  exact initial_unique_right (A:=fun Y => s^2+(physicalPotential p ell Y:ℂ))
    (by have := (physical_potential_properties p ell hell).1; fun_prop)
    (fun Y _ => value_hasDerivAt p ell hell σ s Y)
    (fun Y _ => first_hasDerivAt p ell hell σ s Y)
    (fun _ hY => RightJost.value_hasDerivAt p ell hell hσ hs hd hY)
    (fun _ hY => RightJost.first_hasDerivAt p ell hell hσ hs hd hY)
    (congrArg Prod.fst hi) (congrArg Prod.snd hi) hX

theorem value_eq_spatial (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) {X : ℝ} (hX : 0 < X) :
    value p ell σ s X = spatialJost p ell σ s (X:ℂ) :=
  congrArg Prod.fst (state_eq_spatial p ell hell hσ hs hd hX)

theorem first_eq_spatial (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) {X : ℝ} (hX : 0 < X) :
    first p ell σ s X = deriv (spatialJost p ell σ s) (X:ℂ) :=
  congrArg Prod.snd (state_eq_spatial p ell hell hσ hs hd hX)

/-- The already normalized actual right basis also extends globally.
Its order is (opposite sigma/opposite s, sigma/s), so W=-2s. This is a
basis W, not a claim that the full IN/UP denominator never vanishes. -/
theorem global_basis_W (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) (X : ℝ) :
    RWZ.wronskian (value p ell (-σ) (-s) X) (first p ell (-σ) (-s) X)
      (value p ell σ s X) (first p ell σ s X) = -2*s := by
  have hw (Y : ℝ) : HasDerivAt
      (fun t => RWZ.wronskian (value p ell (-σ) (-s) t) (first p ell (-σ) (-s) t)
        (value p ell σ s t) (first p ell σ s t)) 0 Y := by
    have hd1 := first_hasDerivAt p ell hell (-σ) (-s) Y
    simp only [neg_sq] at hd1
    convert ((value_hasDerivAt p ell hell (-σ) (-s) Y).mul (first_hasDerivAt p ell hell σ s Y)).sub
      ((value_hasDerivAt p ell hell σ s Y).mul hd1) using 1
    dsimp [RWZ.wronskian]
    ring
  have hc := is_const_of_deriv_eq_zero (fun Y => (hw Y).differentiableAt)
    (fun Y => (hw Y).deriv) X 1
  rw [value_eq_spatial p ell hell (RightJost.opposite_direction hσ) (neg_ne_zero.mpr hs)
      (by rwa [RightJost.opposite_damping]) (by norm_num : (0:ℝ)<1),
    first_eq_spatial p ell hell (RightJost.opposite_direction hσ) (neg_ne_zero.mpr hs)
      (by rwa [RightJost.opposite_damping]) (by norm_num : (0:ℝ)<1),
    value_eq_spatial p ell hell hσ hs hd (by norm_num : (0:ℝ)<1),
    first_eq_spatial p ell hell hσ hs hd (by norm_num : (0:ℝ)<1)] at hc
  exact hc.trans (RightJost.basisW_eq p ell hell hσ hs hd (by norm_num : (0:ℝ)<1))

end RWZ.ContinuedUP

#print axioms RWZ.ContinuedUP.initial_unique_right
#print axioms RWZ.ContinuedUP.state_eq_spatial
#print axioms RWZ.ContinuedUP.global_basis_W
