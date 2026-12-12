import RWZ.HorizonSplitResidue

namespace RWZ
open Set Filter
open scoped Topology
set_option maxHeartbeats 1000000

noncomputable def horizonUpConnectionA (d : PhysicalHorizonExpansion) (s : ℂ) (U : ℝ → ℂ) : ℂ :=
  (canonicalHorizon d s 0*deriv U 0-deriv (canonicalHorizon d s) 0*U 0)/(-2*s)
noncomputable def horizonUpConnectionB (d : PhysicalHorizonExpansion) (s : ℂ) (U : ℝ → ℂ) : ℂ :=
  (U 0*deriv (canonicalHorizon d (-s)) 0-deriv U 0*canonicalHorizon d (-s) 0)/(-2*s)

/-- Cramer's rule plus actual IVP uniqueness gives the global connection to
any classical UP candidate. No prescribed connection or Green identity is
an assumption. A physically normalized continued UP family is still OPEN. -/
theorem horizon_up_connection (d : PhysicalHorizonExpansion) (s : ℂ)
    (hs0 : s ≠ 0) (hs : HorizonNonresonant s) (hms : HorizonNonresonant (-s))
    (U : ℝ → ℂ) (hU : ∀ X, HasDerivAt U (deriv U X) X)
    (hUU : ∀ X, HasDerivAt (deriv U) ((s^2+(d.V X:ℂ))*U X) X) :
    U = fun X => horizonUpConnectionA d s U*canonicalHorizon d (-s) X+
      horizonUpConnectionB d s U*canonicalHorizon d s X := by
  let A := horizonUpConnectionA d s U
  let B := horizonUpConnectionB d s U
  let g := fun X => A*canonicalHorizon d (-s) X+B*canonicalHorizon d s X
  have hH (t : ℂ) (X : ℝ) : HasDerivAt (canonicalHorizon d t) (deriv (canonicalHorizon d t) X) X :=
    (continued_horizon_derivative d.continuous d.w (horizonExpansionAnchor d) t X).differentiableAt.hasDerivAt
  have hgd' (X : ℝ) : HasDerivAt g
      (A*deriv (canonicalHorizon d (-s)) X+B*deriv (canonicalHorizon d s) X) X :=
    ((hH (-s) X).const_mul A).add ((hH s X).const_mul B)
  have hgd : deriv g = fun X => A*deriv (canonicalHorizon d (-s)) X+B*deriv (canonicalHorizon d s) X :=
    funext (fun X => (hgd' X).deriv)
  have hgdd (X : ℝ) : HasDerivAt (deriv g) ((s^2+(d.V X:ℂ))*g X) X := by
    rw [hgd]
    have h := ((canonical_horizon_ode d (-s) X).const_mul A).add ((canonical_horizon_ode d s X).const_mul B)
    convert h using 1
    dsimp [g]
    simp only [neg_sq]
    ring
  have hW := horizon_basis_wronskian d s 0 hs0 hs hms
  unfold horizonBasisWronskian at hW
  have hg0 : g 0 = U 0 := by
    dsimp [g,A,B,horizonUpConnectionA,horizonUpConnectionB]
    field_simp [hs0]
    linear_combination (U 0)*hW
  have hg1 : deriv g 0 = deriv U 0 := by
    rw [hgd]
    dsimp [A,B,horizonUpConnectionA,horizonUpConnectionB]
    field_simp [hs0]
    linear_combination (deriv U 0)*hW
  exact complex_scalar_ode_initial_unique
    (continuous_const.add (Complex.continuous_ofReal.comp d.continuous)) hU hUU
    (fun X => (hgd' X).differentiableAt.hasDerivAt) hgdd 0 hg0.symm hg1.symm

noncomputable def horizonUpQuotient (d : PhysicalHorizonExpansion) (s : ℂ) (U : ℝ → ℂ) (X Y : ℝ) : ℂ :=
  canonicalHorizon d s (min X Y)*U (max X Y)/
    (canonicalHorizon d s 0*deriv U 0-deriv (canonicalHorizon d s) 0*U 0)

noncomputable def horizonConnectedReflectedSplit (d : PhysicalHorizonExpansion) (s : ℂ)
    (U : ℝ → ℂ) (X Y : ℝ) : ℂ :=
  (horizonUpConnectionB d s U/horizonUpConnectionA d s U)*canonicalHorizon d s X*canonicalHorizon d s Y/(-2*s)

/-- Exact algebraic direct/reflected identity for a classical UP candidate.
Its frequency continuation/regularity and absence of a full-Green pole have
not been assumed or proved by this finite connection theorem. -/
theorem horizon_up_split_identity (d : PhysicalHorizonExpansion) (s : ℂ)
    (hs0 : s ≠ 0) (hs : HorizonNonresonant s) (hms : HorizonNonresonant (-s))
    (U : ℝ → ℂ) (hU : ∀ X, HasDerivAt U (deriv U X) X)
    (hUU : ∀ X, HasDerivAt (deriv U) ((s^2+(d.V X:ℂ))*U X) X)
    (hA : horizonUpConnectionA d s U ≠ 0) (X Y : ℝ) :
    horizonUpQuotient d s U X Y = horizonDirectSplit d s X Y+horizonConnectedReflectedSplit d s U X Y := by
  have hc := congrFun (horizon_up_connection d s hs0 hs hms U hU hUU) (max X Y)
  have hd : canonicalHorizon d s 0*deriv U 0-deriv (canonicalHorizon d s) 0*U 0 =
      horizonUpConnectionA d s U*(-2*s) := by
    unfold horizonUpConnectionA
    exact (div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hs0)).symm
  unfold horizonUpQuotient horizonDirectSplit horizonConnectedReflectedSplit
  rw [hd,hc]
  rcases le_total X Y with h|h
  · rw [min_eq_left h,max_eq_right h]
    field_simp [hs0,hA] <;> ring
  · rw [min_eq_right h,max_eq_left h]
    field_simp [hs0,hA] <;> ring

end RWZ
