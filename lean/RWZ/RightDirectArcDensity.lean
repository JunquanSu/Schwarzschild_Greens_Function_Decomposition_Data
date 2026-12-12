import RWZ.RightDirectArcBasis
import RWZ.Arc

namespace RWZ
open Real Complex Set Filter MeasureTheory intervalIntegral
open scoped Topology
open ExteriorJost

noncomputable def rightDirectArcBranchDensity (p : Parity) (ell : ℕ) (σ η : ℝ)
    (j : ℕ) (T X Y θ : ℝ) : ℂ :=
  Complex.exp (rightDirectArcS η j θ*(T:ℂ))*
    rightDirectArcSplit p ell σ (rightDirectArcS η j θ) X Y*
      (-(η:ℂ)*rightDirectArcS η j θ)

noncomputable def rightDirectArcDensity (p : Parity) (ell : ℕ) (η : ℝ)
    (j : ℕ) (T X Y θ : ℝ) : ℂ :=
  rightDirectArcBranchDensity p ell (rightDirectArcBank (rightDirectArcK η j θ)) η j T X Y θ

theorem right_direct_arc_density_source (p : Parity) (ell : ℕ) (η : ℝ)
    (j : ℕ) (T X Y θ : ℝ) :
    rightDirectArcDensity p ell η j T X Y θ =
      Complex.exp (-Complex.I*rightDirectArcK η j θ*T)*
        rightDirectArcSplitK p ell (rightDirectArcK η j θ) X Y*
        ((η:ℂ)*Complex.I*rightDirectArcK η j θ) := by
  unfold rightDirectArcDensity rightDirectArcBranchDensity rightDirectArcSplitK rightDirectArcS
  ring

theorem right_direct_arc_branch_factor (p : Parity) (ell : ℕ) (σ η : ℝ)
    (j : ℕ) (T X Y θ : ℝ) :
    rightDirectArcBranchDensity p ell σ η j T X Y θ =
      ((η:ℂ)/2)*Complex.exp (rightDirectArcS η j θ*((T-|X-Y|):ℝ))*
        rightDirectArcEnvelope p ell (-σ) (-rightDirectArcS η j θ) (min X Y)*
        rightDirectArcEnvelope p ell σ (rightDirectArcS η j θ) (max X Y) := by
  let s := rightDirectArcS η j θ
  have hs : s ≠ 0 := by
    apply norm_pos_iff.mp
    rw [right_direct_arc_s_norm]
    exact good_radius_positive j
  have hex : Complex.exp (s*(T:ℂ))*Complex.exp (s*(min X Y:ℝ))*
      Complex.exp ((-s)*(max X Y:ℝ)) = Complex.exp (s*((T-|X-Y|):ℝ)) := by
    rw [←Complex.exp_add,←Complex.exp_add]
    congr 1
    have hm := max_sub_min_eq_abs' X Y
    have hc := congrArg Complex.ofReal (show T+min X Y-max X Y=T-|X-Y| by linarith)
    push_cast at hc ⊢
    linear_combination s*hc
  unfold rightDirectArcBranchDensity rightDirectArcSplit RightJost.directSplit
  rw [right_direct_arc_value_factor,right_direct_arc_value_factor]
  simp only [neg_neg]
  change _ = ((η:ℂ)/2)*Complex.exp (s*((T-|X-Y|):ℝ))*
    rightDirectArcEnvelope p ell (-σ) (-s) (min X Y)*
    rightDirectArcEnvelope p ell σ s (max X Y)
  rw [←hex]
  dsimp only [s] at hs ⊢
  field_simp [hs]
  <;> ring

theorem right_direct_arc_density_factor (p : Parity) (ell : ℕ) (η : ℝ)
    (j : ℕ) (T X Y θ : ℝ) :
    rightDirectArcDensity p ell η j T X Y θ =
      ((η:ℂ)/2)*Complex.exp (rightDirectArcS η j θ*((T-|X-Y|):ℝ))*
        rightDirectArcEnvelope p ell (-(rightDirectArcBank (rightDirectArcK η j θ)))
          (-rightDirectArcS η j θ) (min X Y)*
        rightDirectArcEnvelope p ell (rightDirectArcBank (rightDirectArcK η j θ))
          (rightDirectArcS η j θ) (max X Y) :=
  right_direct_arc_branch_factor p ell _ η j T X Y θ

/-- Fixed-bank parameter continuity includes zero damping. -/
theorem right_direct_arc_value_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X : ℝ) (hX : 0 < X) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ContinuousOn (fun s => RightJost.value p ell σ s X) (closedRayDamping σ) := by
  have hh := (outgoing_closed_parameter_continuous p ell hell hX hσ 0).1
  have he : (fun s => RightJost.value p ell σ s X) = fun s => outgoingJost p ell X σ s 0 := by
    funext s
    simpa [RightJost.value,exteriorRayPoint] using spatial_jost_ray p ell X σ 0 s
  rw [he]
  exact hh

theorem right_direct_arc_branch_continuous (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (η : ℝ) (j : ℕ) (T : ℝ)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (S : Set ℝ)
    (hd : ∀ θ ∈ S, 0 ≤ (damping (rightDirectArcS η j θ) σ).re) :
    ContinuousOn (rightDirectArcBranchDensity p ell σ η j T X Y) S := by
  have hs0 (θ : ℝ) : rightDirectArcS η j θ ≠ 0 := by
    apply norm_pos_iff.mp
    rw [right_direct_arc_s_norm]
    exact good_radius_positive j
  have hU := (right_direct_arc_value_continuous p ell hell (max X Y) (lt_max_of_lt_left hX) hσ).comp
    (right_direct_arc_s_continuous η j).continuousOn (fun θ hθ => ⟨hd θ hθ,hs0 θ⟩)
  have hD := (right_direct_arc_value_continuous p ell hell (min X Y) (lt_min hX hY)
    (RightJost.opposite_direction hσ)).comp (right_direct_arc_s_continuous η j).neg.continuousOn
      (fun θ hθ => ⟨by rw [RightJost.opposite_damping]; exact hd θ hθ,neg_ne_zero.mpr (hs0 θ)⟩)
  have hden : ∀ θ ∈ S, (-2:ℂ)*rightDirectArcS η j θ ≠ 0 := fun θ _ => mul_ne_zero (by norm_num) (hs0 θ)
  unfold rightDirectArcBranchDensity rightDirectArcSplit RightJost.directSplit
  exact (((((right_direct_arc_s_continuous η j).mul continuous_const).cexp).continuousOn).mul
    ((hD.mul hU).div (continuous_const.mul (right_direct_arc_s_continuous η j)).continuousOn hden)).mul
    (continuous_const.mul (right_direct_arc_s_continuous η j)).continuousOn

end RWZ
