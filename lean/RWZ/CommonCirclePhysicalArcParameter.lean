import RWZ.CommonCirclePhysicalGreen
import RWZ.RightDirectArcIntegral

namespace RWZ
open Real Complex Set Filter Metric MeasureTheory intervalIntegral
open scoped Topology
open ExteriorJost

noncomputable def fullLowerBranchDensity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ : ℝ) (n : ℕ) (T X Y θ : ℝ) : ℂ :=
  Complex.exp (rightDirectArcS (-1) n θ*(T:ℂ))*
    ContinuedUP.green p ell hell σ (rightDirectArcS (-1) n θ) X Y*
      rightDirectArcS (-1) n θ

noncomputable def fullLowerDensity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (n : ℕ) (T X Y θ : ℝ) : ℂ :=
  fullLowerBranchDensity p ell hell (rightDirectArcBank (rightDirectArcK (-1) n θ)) n T X Y θ

/-- Frequency continuity of the genuine quotient on a closed bank path.
The denominator must be nonzero; actual large-circle consumers prove it. -/
theorem full_green_curve_continuous (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (X Y : ℝ) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (S : Set ℝ) (f : ℝ→ℂ)
    (hf : ContinuousOn f S) (hd : ∀ θ∈S, f θ∈closedRayDamping σ)
    (hn : ∀ θ∈S, HorizonNonresonant (f θ))
    (hw : ∀ θ∈S, ContinuedUP.fullW p ell hell σ (f θ)≠0) :
    ContinuousOn (fun θ=>ContinuedUP.green p ell hell σ (f θ) X Y) S := by
  have hH (Z : ℝ) : ContinuousOn (fun θ=>(ContinuedUP.incoming p ell hell (f θ)).value Z) S ∧
      ContinuousOn (fun θ=>deriv (ContinuedUP.incoming p ell hell (f θ)).value Z) S := by
    constructor
    · intro θ hθ
      exact ((PhysicalIncidence.H_rows_continuous p ell hell Z (hn θ hθ)).1).comp_continuousWithinAt (hf θ hθ)
    · intro θ hθ
      exact ((PhysicalIncidence.H_rows_continuous p ell hell Z (hn θ hθ)).2).comp_continuousWithinAt (hf θ hθ)
  have hU (Z : ℝ) := (ContinuedUP.state_closed_continuous p ell hell hσ Z).comp hf hd
  have hW := (((hH 0).1.mul (hU 0).snd).sub ((hU 0).fst.mul (hH 0).2))
  have he : (fun θ=>ContinuedUP.fullW p ell hell σ (f θ))=
      (fun θ=>(ContinuedUP.incoming p ell hell (f θ)).value 0*ContinuedUP.first p ell σ (f θ) 0-
        ContinuedUP.value p ell σ (f θ) 0*deriv (ContinuedUP.incoming p ell hell (f θ)).value 0) := by
    funext θ
    exact ContinuedUP.fullW_at p ell hell σ (f θ) 0
  have hWc : ContinuousOn (fun θ=>ContinuedUP.fullW p ell hell σ (f θ)) S := by rw [he];exact hW
  have hc := (((hH (min X Y)).1).mul (hU (max X Y)).fst).div hWc hw
  exact hc.congr (fun θ _=>(ContinuedUP.green_quotient p ell hell σ (f θ) X Y).symm)

theorem full_lower_branch_continuous (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (σ : ℝ) (hσ : σ=1 ∨ σ= -1) (n : ℕ) (T X Y : ℝ) (S : Set ℝ)
    (hd : ∀ θ∈S, 0≤(damping (rightDirectArcS (-1) n θ) σ).re)
    (hw : ∀ θ∈S, ContinuedUP.fullW p ell hell σ (rightDirectArcS (-1) n θ)≠0) :
    ContinuousOn (fullLowerBranchDensity p ell hell σ n T X Y) S := by
  have hs0 (θ : ℝ) : rightDirectArcS (-1) n θ≠0 := by
    apply norm_pos_iff.mp
    rw [right_direct_arc_s_norm]
    exact good_radius_positive n
  have hn (θ : ℝ) : HorizonNonresonant (rightDirectArcS (-1) n θ) :=
    good_circle_horizon_nonresonant n (right_direct_arc_s_norm (-1) n θ)
  have hc := full_green_curve_continuous p ell hell X Y hσ S _
    (right_direct_arc_s_continuous (-1) n).continuousOn (fun θ hθ=>⟨hd θ hθ,hs0 θ⟩)
      (fun θ _=>hn θ) hw
  unfold fullLowerBranchDensity
  exact (((right_direct_arc_s_continuous (-1) n).mul continuous_const).cexp.continuousOn.mul hc).mul
    (right_direct_arc_s_continuous (-1) n).continuousOn

end RWZ
