import RWZ.PhysicalIncidenceFrequency
import RWZ.HorizonSplitResidueConnection
import RWZ.RightDirectArc
import RWZ.HorizonLowerPropagation

namespace RWZ.ReflectedLowerContours
open Set Filter Metric Real Complex MeasureTheory ExteriorJost
open scoped Topology

/-- Reuse the existing coefficient-defined right reflection. -/
noncomputable def rightKernel (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ : ℝ) (s : ℂ) (X Y : ℝ) : ℂ := RightJost.reflectedSplit p ell hell σ s X Y

/-- The existing coefficient-defined horizon split, with the GENUINE
continued-UP column as its argument, at every continued frequency. -/
noncomputable def leftKernel (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ : ℝ) (s : ℂ) (X Y : ℝ) : ℂ :=
  horizonConnectedReflectedSplit (horizonArcExpansion p ell hell) s (ContinuedUP.value p ell σ s) X Y

theorem incoming_arc (p : Parity) (ell : ℕ) (hell : 2≤ell) (s : ℂ) :
    (ContinuedUP.incoming p ell hell s).value=canonicalHorizon (horizonArcExpansion p ell hell) s := by
  cases p <;> rfl

theorem left_connectionA (p : Parity) (ell : ℕ) (hell : 2≤ell) (σ : ℝ) (s : ℂ) :
    horizonUpConnectionA (horizonArcExpansion p ell hell) s (ContinuedUP.value p ell σ s)=
      PhysicalIncidence.Ainc p ell hell σ s := by
  rw [PhysicalIncidence.Ainc,ContinuedUP.fullW_at p ell hell σ s 0,incoming_arc]
  unfold horizonUpConnectionA RWZ.wronskian
  rw [(ContinuedUP.value_hasDerivAt p ell hell σ s 0).deriv]
  ring

theorem left_quotient_green (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ : ℝ) (s : ℂ) (X Y : ℝ) :
    horizonUpQuotient (horizonArcExpansion p ell hell) s (ContinuedUP.value p ell σ s) X Y=
      ContinuedUP.green p ell hell σ s X Y := by
  rw [ContinuedUP.green_quotient,ContinuedUP.fullW_at p ell hell σ s 0,incoming_arc]
  unfold horizonUpQuotient RWZ.wronskian
  rw [(ContinuedUP.value_hasDerivAt p ell hell σ s 0).deriv]
  ring

/-- All frequencies here use the actual finite-IVP UP and its actual ODE;
the upper-half-plane Laplace construction is not inserted in the LHP. -/
theorem left_eq_full_sub_direct (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ : ℝ) {s : ℂ} (hs0 : s≠0) (hn : HorizonNonresonant s)
    (hm : HorizonNonresonant (-s)) (hw : ContinuedUP.fullW p ell hell σ s≠0) (X Y : ℝ) :
    leftKernel p ell hell σ s X Y=ContinuedUP.green p ell hell σ s X Y-
      horizonDirectSplit (horizonArcExpansion p ell hell) s X Y := by
  have hd : deriv (ContinuedUP.value p ell σ s)=ContinuedUP.first p ell σ s :=
    funext fun Z=>(ContinuedUP.value_hasDerivAt p ell hell σ s Z).deriv
  have hU (Z : ℝ) : HasDerivAt (ContinuedUP.value p ell σ s)
      (deriv (ContinuedUP.value p ell σ s) Z) Z := by
    rw [hd]
    exact ContinuedUP.value_hasDerivAt p ell hell σ s Z
  have hUU (Z : ℝ) : HasDerivAt (deriv (ContinuedUP.value p ell σ s))
      ((s^2+((horizonArcExpansion p ell hell).V Z:ℂ))*ContinuedUP.value p ell σ s Z) Z := by
    rw [hd,horizon_state_bounds_expansion_potential]
    exact ContinuedUP.first_hasDerivAt p ell hell σ s Z
  have hA : horizonUpConnectionA (horizonArcExpansion p ell hell) s (ContinuedUP.value p ell σ s)≠0 := by
    rw [left_connectionA,PhysicalIncidence.Ainc]
    exact div_ne_zero hw (mul_ne_zero (by norm_num) hs0)
  have he := horizon_up_split_identity (horizonArcExpansion p ell hell) s hs0 hn hm
    (ContinuedUP.value p ell σ s) hU hUU hA X Y
  rw [left_quotient_green] at he
  change horizonConnectedReflectedSplit _ _ _ _ _=_
  linear_combination -he

theorem right_quotient_green (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} {s : ℂ} (hσ : σ=1∨σ=-1) (hs0 : s≠0)
    (hd : 0≤(damping s σ).re) {X Y : ℝ} (hX : 0<X) :
    RightJost.fullQuotient p ell hell σ s X Y=ContinuedUP.green p ell hell σ s X Y := by
  rw [ContinuedUP.green_quotient,ContinuedUP.fullW_at p ell hell σ s 1,
    PhysicalIncidence.incoming_eq_old_horizon,
    ContinuedUP.value_eq_spatial p ell hell hσ hs0 hd (lt_max_of_lt_left hX),
    ContinuedUP.value_eq_spatial p ell hell hσ hs0 hd (by norm_num : (0:ℝ)<1),
    ContinuedUP.first_eq_spatial p ell hell hσ hs0 hd (by norm_num : (0:ℝ)<1)]
  rfl

theorem right_eq_full_sub_direct (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} {s : ℂ} (hσ : σ=1∨σ=-1) (hs0 : s≠0) (hd : 0≤(damping s σ).re)
    (hw : ContinuedUP.fullW p ell hell σ s≠0) {X Y : ℝ} (hX : 0<X) (hY : 0<Y) :
    rightKernel p ell hell σ s X Y=ContinuedUP.green p ell hell σ s X Y-
      rightDirectArcSplit p ell σ s X Y := by
  have hA : RightJost.connectionA p ell hell σ s≠0 := by
    rw [←PhysicalIncidence.Ainc_eq_old_connectionA p ell hell hσ hs0 hd,PhysicalIncidence.Ainc]
    exact div_ne_zero hw (mul_ne_zero (by norm_num) hs0)
  have he := RightJost.full_eq_direct_add_reflected p ell hell hσ hs0 hd hA hX hY
  rw [right_quotient_green p ell hell hσ hs0 hd hX] at he
  change RightJost.reflectedSplit _ _ _ _ _ _ _=_
  unfold rightDirectArcSplit
  linear_combination -he

end RWZ.ReflectedLowerContours
