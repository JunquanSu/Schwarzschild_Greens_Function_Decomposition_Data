import RWZ.ContinuedUPKernel
import RWZ.RightJostConnectionPhysical

/-! Actual canonical-H / global-continued-UP incidence coefficients.
These are not free columns or conditional model solutions. No lower
full-W nonvanishing or matching estimate is assumed.
-/
namespace RWZ.PhysicalIncidence
open Set Filter MeasureTheory GreenKernel ExteriorJost
open scoped Topology

noncomputable def Ainc (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (σ : ℝ) (s : ℂ) : ℂ :=
  ContinuedUP.fullW p ell hell σ s/(-2*s)

noncomputable def Aref (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (σ : ℝ) (s : ℂ) : ℂ :=
  RWZ.wronskian (ContinuedUP.value p ell (-σ) (-s) 0) (ContinuedUP.first p ell (-σ) (-s) 0)
    ((ContinuedUP.incoming p ell hell s).value 0) (deriv (ContinuedUP.incoming p ell hell s).value 0)/(-2*s)

theorem Ainc_at (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (σ : ℝ) (s : ℂ) (X : ℝ) :
    Ainc p ell hell σ s = RWZ.wronskian
      ((ContinuedUP.incoming p ell hell s).value X) (deriv (ContinuedUP.incoming p ell hell s).value X)
      (ContinuedUP.value p ell σ s X) (ContinuedUP.first p ell σ s X)/(-2*s) := by
  unfold Ainc
  rw [ContinuedUP.fullW_at p ell hell σ s X]

theorem Aref_at (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (σ : ℝ) (s : ℂ) (X : ℝ) :
    Aref p ell hell σ s = RWZ.wronskian
      (ContinuedUP.value p ell (-σ) (-s) X) (ContinuedUP.first p ell (-σ) (-s) X)
      ((ContinuedUP.incoming p ell hell s).value X) (deriv (ContinuedUP.incoming p ell hell s).value X)/(-2*s) := by
  let H := ContinuedUP.incoming p ell hell s
  have hw (Y : ℝ) : HasDerivAt (fun Z => RWZ.wronskian
      (ContinuedUP.value p ell (-σ) (-s) Z) (ContinuedUP.first p ell (-σ) (-s) Z)
      (H.value Z) (deriv H.value Z)) 0 Y := by
    have hD := ContinuedUP.first_hasDerivAt p ell hell (-σ) (-s) Y
    simp only [neg_sq] at hD
    convert ((ContinuedUP.value_hasDerivAt p ell hell (-σ) (-s) Y).mul (H.hasDeriv_first Y)).sub
      ((H.hasDeriv_value Y).mul hD) using 1
    dsimp [RWZ.wronskian]
    ring
  unfold Aref
  rw [is_const_of_deriv_eq_zero (fun Y => (hw Y).differentiableAt)
    (fun Y => (hw Y).deriv) 0 X]

theorem Ainc_anchor_independent (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℝ) (s : ℂ) (X Y : ℝ) :
    RWZ.wronskian ((ContinuedUP.incoming p ell hell s).value X)
      (deriv (ContinuedUP.incoming p ell hell s).value X)
      (ContinuedUP.value p ell σ s X) (ContinuedUP.first p ell σ s X)/(-2*s) =
    RWZ.wronskian ((ContinuedUP.incoming p ell hell s).value Y)
      (deriv (ContinuedUP.incoming p ell hell s).value Y)
      (ContinuedUP.value p ell σ s Y) (ContinuedUP.first p ell σ s Y)/(-2*s) :=
  (Ainc_at p ell hell σ s X).symm.trans (Ainc_at p ell hell σ s Y)

/-- Actual H and its derivative connect to the normalized opposite bank
and actual outgoing bank at EVERY real X. Ainc may vanish in a lower bank. -/
theorem connection_rows (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ=1 ∨ σ=-1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) (X : ℝ) :
    (ContinuedUP.incoming p ell hell s).value X =
      Ainc p ell hell σ s*ContinuedUP.value p ell (-σ) (-s) X+
        Aref p ell hell σ s*ContinuedUP.value p ell σ s X ∧
    deriv (ContinuedUP.incoming p ell hell s).value X =
      Ainc p ell hell σ s*ContinuedUP.first p ell (-σ) (-s) X+
        Aref p ell hell σ s*ContinuedUP.first p ell σ s X := by
  rw [Ainc_at p ell hell σ s X,Aref_at p ell hell σ s X]
  exact RightJost.cramer_state _ _ _ _ _ _ _ (mul_ne_zero (by norm_num) hs)
    (ContinuedUP.global_basis_W p ell hell hσ hs hd X)

theorem fullW_eq_incidence (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℝ) {s : ℂ} (hs : s ≠ 0) :
    ContinuedUP.fullW p ell hell σ s = Ainc p ell hell σ s*(-2*s) := by
  exact (div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hs)).symm

theorem Ainc_zero_iff_fullW_zero (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (σ : ℝ) {s : ℂ} (hs : s ≠ 0) :
    Ainc p ell hell σ s = 0 ↔ ContinuedUP.fullW p ell hell σ s = 0 := by
  simp [Ainc,div_eq_zero_iff,hs]

/-- Physical nonvanishing uses the ACTUAL canonical IN/UP W theorem,
including Re(s)=0,s!=0. No mass or incidence estimate is an input. -/
theorem Ainc_closed_nonzero (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ=1 ∨ σ=-1) (hs : 0 ≤ s.re) (hs0 : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) : Ainc p ell hell σ s ≠ 0 :=
  div_ne_zero (ContinuedUP.fullW_closed_nonzero p ell hell hσ hs hs0 hd)
    (mul_ne_zero (by norm_num) hs0)

theorem incoming_eq_old_horizon (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (s : ℂ) :
    (ContinuedUP.incoming p ell hell s).value = RightJost.horizonValue p ell hell s := by
  cases p <;> rfl

/-- Compatibility with MAIN's previously proved positive-real-X actual
incidence coefficient. No old family or normalization is replaced. -/
theorem Ainc_eq_old_connectionA (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ=1 ∨ σ=-1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) : Ainc p ell hell σ s = RightJost.connectionA p ell hell σ s := by
  rw [Ainc_at p ell hell σ s 1,incoming_eq_old_horizon,
    ContinuedUP.value_eq_spatial p ell hell hσ hs hd (by norm_num : (0:ℝ)<1),
    ContinuedUP.first_eq_spatial p ell hell hσ hs hd (by norm_num : (0:ℝ)<1)]
  rfl

theorem Aref_eq_old_connectionB (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {σ : ℝ} {s : ℂ} (hσ : σ=1 ∨ σ=-1) (hs : s ≠ 0)
    (hd : 0 ≤ (damping s σ).re) : Aref p ell hell σ s = RightJost.connectionB p ell hell σ s := by
  rw [Aref_at p ell hell σ s 1,incoming_eq_old_horizon,
    ContinuedUP.value_eq_spatial p ell hell (RightJost.opposite_direction hσ) (neg_ne_zero.mpr hs)
      (by rwa [RightJost.opposite_damping]) (by norm_num : (0:ℝ)<1),
    ContinuedUP.first_eq_spatial p ell hell (RightJost.opposite_direction hσ) (neg_ne_zero.mpr hs)
      (by rwa [RightJost.opposite_damping]) (by norm_num : (0:ℝ)<1)]
  rfl

end RWZ.PhysicalIncidence

#print axioms RWZ.PhysicalIncidence.Ainc_anchor_independent
#print axioms RWZ.PhysicalIncidence.connection_rows
#print axioms RWZ.PhysicalIncidence.Ainc_closed_nonzero
#print axioms RWZ.PhysicalIncidence.Ainc_eq_old_connectionA
