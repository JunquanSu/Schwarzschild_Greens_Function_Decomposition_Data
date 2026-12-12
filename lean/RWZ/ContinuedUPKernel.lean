import RWZ.ContinuedUPIdentification
import RWZ.HorizonSplitResidueUpperModesBasic
import RWZ.GreenKernelIntegral

/-! Actual continued canonical-IN/global-UP Green quotient. Outside the
physical closed UHP its unit source requires an EXPLICIT nonzero full W.
The separately proved right-basis W=-2s does not discharge that premise.
-/
namespace RWZ.ContinuedUP
open Set Filter MeasureTheory GreenKernel ExteriorJost
open scoped Topology

noncomputable def incoming (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (s : ℂ) :
    ClassicalSolution (fun X => s^2+(physicalPotential p ell X:ℂ)) :=
  classicalOfState (by have := (physical_potential_properties p ell hell).1; fun_prop)
    (canonicalHorizon (horizonUpperModesExpansion p ell hell) s)
    (fun X => (continued_horizon_derivative (horizonUpperModesExpansion p ell hell).continuous
      (horizonUpperModesExpansion p ell hell).w
      (horizonExpansionAnchor (horizonUpperModesExpansion p ell hell)) s X).differentiableAt.hasDerivAt)
    (fun X => by simpa only [horizon_upper_modes_potential] using
      canonical_horizon_ode (horizonUpperModesExpansion p ell hell) s X)

noncomputable def fullW (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (σ : ℝ) (s : ℂ) : ℂ :=
  denominator (incoming p ell hell s) (classical p ell hell σ s)

noncomputable def green (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (σ : ℝ) (s : ℂ) (X Y : ℝ) : ℂ :=
  radialKernel (incoming p ell hell s) (classical p ell hell σ s) X Y

theorem green_quotient (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (σ : ℝ) (s : ℂ) (X Y : ℝ) :
    green p ell hell σ s X Y =
      (incoming p ell hell s).value (min X Y)*value p ell σ s (max X Y)/fullW p ell hell σ s := rfl

theorem fullW_at (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (σ : ℝ) (s : ℂ) (X : ℝ) :
    fullW p ell hell σ s = RWZ.wronskian
      ((incoming p ell hell s).value X) (deriv (incoming p ell hell s).value X)
      (value p ell σ s X) (first p ell σ s X) := by
  unfold fullW
  rw [←wronskianAt_eq_denominator _ _ X]
  change RWZ.wronskian _ _ _ (deriv (value p ell σ s) X) = _
  rw [value_derivative p ell hell σ s]
  rfl

/-- Algebraic continuity/reciprocity of the explicit quotient. Its
physical +source interpretation is supplied only by the nonzero-W result. -/
theorem green_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (σ : ℝ) (s : ℂ) :
    Continuous (fun P : ℝ × ℝ => green p ell hell σ s P.1 P.2) :=
  radialKernel_continuous _ _

theorem green_reciprocity (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℝ) (s : ℂ) (X Y : ℝ) :
    green p ell hell σ s X Y = green p ell hell σ s Y X :=
  radialKernel_reciprocity _ _ X Y

theorem green_source_jump (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℝ) (s : ℂ) (hW : fullW p ell hell σ s ≠ 0) (Y : ℝ) :
    derivWithin (fun X => green p ell hell σ s X Y) (Ici Y) Y -
      derivWithin (fun X => green p ell hell σ s X Y) (Iic Y) Y = 1 :=
  radialKernel_derivative_jump _ _ hW Y

theorem green_off_source_ode (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℝ) (s : ℂ) {X Y : ℝ} (hXY : X ≠ Y) :
    deriv (deriv (fun Z => green p ell hell σ s Z Y)) X =
      (s^2+(physicalPotential p ell X:ℂ))*green p ell hell σ s X Y :=
  radialKernel_ode _ _ hXY

/-- The actual finite-cutoff continued-kernel action has source +f.
No lower-bank nonvanishing or whole-line inverse is assumed or inferred. -/
theorem green_finite_source (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℝ) (s : ℂ) (hW : fullW p ell hell σ s ≠ 0)
    {f : ℝ → ℂ} (hf : Continuous f) {a b X : ℝ} (ha : a < X) (hb : X < b) :
    deriv (deriv (finiteKernelIntegral (incoming p ell hell s) (classical p ell hell σ s) f a b)) X =
      (s^2+(physicalPotential p ell X:ℂ))*
        finiteKernelIntegral (incoming p ell hell s) (classical p ell hell σ s) f a b X+f X :=
  finiteKernelIntegral_ode _ _ hW hf ha hb

theorem incoming_eq_IN_closed (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    (incoming p ell hell s).value =
      (Volt.inClassical hs hs0 (physical_potential_properties p ell hell).2.1
        (physical_potential_properties p ell hell).1).value := by
  have he := ClosedContinuation.canonical_closed_eq (horizonUpperModesExpansion p ell hell)
    (horizon_upper_modes_integrable p ell hell) s hs hs0
  simpa only [horizon_upper_modes_potential] using he

theorem fullW_closed_eq (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : 0 ≤ s.re) (hs0 : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) :
    fullW p ell hell σ s = denominator
      (Volt.inClassical hs hs0 (physical_potential_properties p ell hell).2.1
        (physical_potential_properties p ell hell).1)
      (Volt.upClassical hs hs0 (physical_potential_properties p ell hell).2.1
        (physical_potential_properties p ell hell).1) := by
  unfold fullW denominator wronskianAt
  change RWZ.wronskian ((incoming p ell hell s).value 0)
    (deriv (incoming p ell hell s).value 0) (value p ell σ s 0) (deriv (value p ell σ s) 0) = _
  rw [incoming_eq_IN_closed p ell hell hs hs0,value_eq_UP_closed p ell hell hσ hs hs0 hd]

theorem fullW_closed_nonzero (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : 0 ≤ s.re) (hs0 : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) : fullW p ell hell σ s ≠ 0 := by
  rw [fullW_closed_eq p ell hell hσ hs hs0 hd]
  exact GreenKernel.RealBoundary.physical_closed_W_nonzero p ell hell hs hs0

theorem green_closed_eq (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : 0 ≤ s.re) (hs0 : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) (X Y : ℝ) :
    green p ell hell σ s X Y = radialKernel
      (Volt.inClassical hs hs0 (physical_potential_properties p ell hell).2.1
        (physical_potential_properties p ell hell).1)
      (Volt.upClassical hs hs0 (physical_potential_properties p ell hell).2.1
        (physical_potential_properties p ell hell).1) X Y := by
  rw [green_quotient,incoming_eq_IN_closed p ell hell hs hs0,
    value_eq_UP_closed p ell hell hσ hs hs0 hd,fullW_closed_eq p ell hell hσ hs hs0 hd]
  rfl

theorem green_UHP_eq (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : 0 < s.re)
    (hd : 0 ≤ (damping s σ).re) (X Y : ℝ) :
    green p ell hell σ s X Y = upperPhysicalKernel p ell hell s hs X Y :=
  green_closed_eq p ell hell hσ hs.le (by intro he; simp [he] at hs) hd X Y

theorem green_closed_source (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ = 1 ∨ σ = -1) (hs : 0 ≤ s.re) (hs0 : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) (Y : ℝ) :
    derivWithin (fun X => green p ell hell σ s X Y) (Ici Y) Y -
      derivWithin (fun X => green p ell hell σ s X Y) (Iic Y) Y = 1 :=
  green_source_jump p ell hell σ s (fullW_closed_nonzero p ell hell hσ hs hs0 hd) Y

end RWZ.ContinuedUP

#print axioms RWZ.ContinuedUP.green_source_jump
#print axioms RWZ.ContinuedUP.green_finite_source
#print axioms RWZ.ContinuedUP.fullW_closed_nonzero
#print axioms RWZ.ContinuedUP.green_UHP_eq
#print axioms RWZ.ContinuedUP.green_closed_source
