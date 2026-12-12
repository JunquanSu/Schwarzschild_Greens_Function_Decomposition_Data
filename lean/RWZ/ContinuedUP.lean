import RWZ.RightJostBasis
import RWZ.PhysicalFrobeniusPropagationTransport
import RWZ.GreenKernelPhysical

/-! Actual outgoing seed at real anchor 1, propagated to every real X.
The seed is unchanged: outgoingJost and its SPATIAL outgoingPrime, not the
ray tangent derivative. No new boundary normalization is chosen.
-/
namespace RWZ.ContinuedUP
open Set Filter MeasureTheory GreenKernel ExteriorJost
open scoped Topology

noncomputable def state (p : Parity) (ell : ℕ) (σ : ℝ) (s : ℂ) (X : ℝ) : RadialState :=
  physicalRadialPropagator (physicalPotential p ell) s 1 X
    (outgoingJost p ell 1 σ s 0,outgoingPrime p ell 1 σ s 0)

noncomputable def value (p : Parity) (ell : ℕ) (σ : ℝ) (s : ℂ) (X : ℝ) : ℂ :=
  (state p ell σ s X).1
noncomputable def first (p : Parity) (ell : ℕ) (σ : ℝ) (s : ℂ) (X : ℝ) : ℂ :=
  (state p ell σ s X).2

theorem state_initial (p : Parity) (ell : ℕ) (σ : ℝ) (s : ℂ) :
    state p ell σ s 1 = (outgoingJost p ell 1 σ s 0,outgoingPrime p ell 1 σ s 0) := by
  simp [state,physical_radial_propagator_initial]

theorem state_hasDerivAt (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℝ) (s : ℂ) (X : ℝ) :
    HasDerivAt (state p ell σ s)
      (first p ell σ s X,(s^2+(physicalPotential p ell X:ℂ))*value p ell σ s X) X :=
  physical_radial_propagator_derivative (physical_potential_properties p ell hell).1 s 1 X _

theorem value_hasDerivAt (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℝ) (s : ℂ) (X : ℝ) : HasDerivAt (value p ell σ s) (first p ell σ s X) X :=
  (state_hasDerivAt p ell hell σ s X).fst

theorem first_hasDerivAt (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℝ) (s : ℂ) (X : ℝ) : HasDerivAt (first p ell σ s)
      ((s^2+(physicalPotential p ell X:ℂ))*value p ell σ s X) X :=
  (state_hasDerivAt p ell hell σ s X).snd

theorem value_derivative (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℝ) (s : ℂ) : deriv (value p ell σ s) = first p ell σ s :=
  funext (fun X => (value_hasDerivAt p ell hell σ s X).deriv)

theorem value_ode (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℝ) (s : ℂ) (X : ℝ) : HasDerivAt (deriv (value p ell σ s))
      ((s^2+(physicalPotential p ell X:ℂ))*value p ell σ s X) X := by
  rw [value_derivative p ell hell σ s]
  exact first_hasDerivAt p ell hell σ s X

noncomputable def classical (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (σ : ℝ) (s : ℂ) :
    ClassicalSolution (fun X => s^2+(physicalPotential p ell X:ℂ)) :=
  classicalOfState (by have := (physical_potential_properties p ell hell).1; fun_prop)
    (value p ell σ s)
    (fun X => (value_hasDerivAt p ell hell σ s X).differentiableAt.hasDerivAt)
    (value_ode p ell hell σ s)

/-- Actual anchor state equals the existing spatial Jost value and spatial
derivative. This fixes the extension's normalization and its second row. -/
theorem seed_eq_spatial (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) :
    (outgoingJost p ell 1 σ s 0,outgoingPrime p ell 1 σ s 0) =
      (RightJost.value p ell σ s 1,RightJost.first p ell σ s 1) := by
  have hp : exteriorRayPoint 1 0 σ 0 = (1:ℂ) := by simp [exteriorRayPoint]
  apply Prod.ext
  · have he := spatial_jost_ray p ell 1 σ 0 s
    rw [hp] at he
    exact he.symm
  · have he := (spatial_jost_derivative_ray p ell hell (by norm_num : (0:ℝ)<1) hσ hs hd 0).deriv
    simpa only [hp] using he.symm

end RWZ.ContinuedUP

#print axioms RWZ.ContinuedUP.state_hasDerivAt
#print axioms RWZ.ContinuedUP.classical
#print axioms RWZ.ContinuedUP.seed_eq_spatial
