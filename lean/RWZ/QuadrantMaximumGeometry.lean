import RWZ.Algebra
import Mathlib.Analysis.Complex.AbsMax

namespace RWZ
open Real Complex Set Filter Metric Bornology
open scoped Topology

def fourthQuadrantAnnulus (r R : ℝ) : Set ℂ :=
  {k | 0<k.re ∧ k.im<0 ∧ r<‖k‖ ∧ ‖k‖<R}

def closedFourthQuadrantAnnulus (r R : ℝ) : Set ℂ :=
  {k | 0≤k.re ∧ k.im≤0 ∧ r≤‖k‖ ∧ ‖k‖≤R}

theorem fourth_quadrant_annulus_open (r R : ℝ) : IsOpen (fourthQuadrantAnnulus r R) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_im continuous_const).inter
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)))

theorem fourth_quadrant_annulus_closed_bound (r R : ℝ) :
    IsClosed (closedFourthQuadrantAnnulus r R) :=
  (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_im continuous_const).inter
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)))

theorem fourth_quadrant_annulus_closure_subset (r R : ℝ) :
    closure (fourthQuadrantAnnulus r R)⊆closedFourthQuadrantAnnulus r R := by
  apply closure_minimal _ (fourth_quadrant_annulus_closed_bound r R)
  intro k hk
  exact ⟨hk.1.le,hk.2.1.le,hk.2.2.1.le,hk.2.2.2.le⟩

theorem fourth_quadrant_annulus_bounded (r R : ℝ) : IsBounded (fourthQuadrantAnnulus r R) := by
  apply (isBounded_ball (x:=(0:ℂ)) (r:=R)).subset
  intro k hk
  simpa only [mem_ball,dist_zero_right] using hk.2.2.2

theorem fourth_quadrant_annulus_frontier (r R : ℝ) {k : ℂ}
    (hk : k∈frontier (fourthQuadrantAnnulus r R)) :
    k∈closedFourthQuadrantAnnulus r R ∧
      (k.re=0 ∨ k.im=0 ∨ ‖k‖=r ∨ ‖k‖=R) := by
  have hb := fourth_quadrant_annulus_closure_subset r R (frontier_subset_closure hk)
  refine ⟨hb,?_⟩
  by_contra h
  push_neg at h
  have hu : k∈fourthQuadrantAnnulus r R := by
    exact ⟨lt_of_le_of_ne hb.1 h.1.symm,lt_of_le_of_ne hb.2.1 h.2.1,
      lt_of_le_of_ne hb.2.2.1 h.2.2.1.symm,lt_of_le_of_ne hb.2.2.2 h.2.2.2⟩
  exact (Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr
    (fourth_quadrant_annulus_open r R))) hk hu

/-- Real-part maximum principle on a bounded set, obtained by applying
the pinned complex maximum-modulus theorem to exp(f). -/
theorem real_part_le_of_frontier {f : ℂ → ℂ} {U : Set ℂ} {C : ℝ}
    (hU : IsBounded U) (hf : DiffContOnCl ℂ f U)
    (hb : ∀ k∈frontier U,(f k).re≤C) {k : ℂ} (hk : k∈closure U) :
    (f k).re≤C := by
  have he : DiffContOnCl ℂ (fun z => Complex.exp (f z)) U := by
    constructor
    · intro z hz
      have hexp : DifferentiableAt ℂ Complex.exp (f z) :=
        (Complex.hasDerivAt_exp (f z)).differentiableAt
      exact DifferentiableAt.comp_differentiableWithinAt
        (𝕜:=ℂ) (f:=f) (g:=Complex.exp) (s:=U) (x:=z) hexp (hf.differentiableOn z hz)
    · exact Complex.continuous_exp.comp_continuousOn hf.2
  have hnorm := Complex.norm_le_of_forall_mem_frontier_norm_le hU he
    (fun z hz => by rw [Complex.norm_exp];exact Real.exp_le_exp.mpr (hb z hz)) hk
  rw [Complex.norm_exp] at hnorm
  exact Real.exp_le_exp.mp hnorm

end RWZ
