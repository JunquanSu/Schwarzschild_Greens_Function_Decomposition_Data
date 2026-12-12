import RWZ.SpectralContourRefinementPoleEdges

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

theorem sum_step_mark (n lo up : ℕ) (hup : up ≤ n) (f : ℕ→ℂ) :
    (∑ i∈range n,stepMark lo up i*f i)=∑ i∈Finset.Ico lo up,f i := by
  classical
  simp only [stepMark,ite_mul,one_mul,zero_mul]
  rw [←sum_filter]
  have he : (range n).filter (fun i => lo ≤ i ∧ i < up)=Finset.Ico lo up := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
    omega
  rw [he]

theorem step_integral_join (x : ℕ→ℝ) (hx : Monotone x) (n lo up : ℕ)
    (hlu : lo ≤ up) (hup : up ≤ n) (f : ℝ→ℂ)
    (hf : IntervalIntegrable f volume (x lo) (x up)) :
    (∑ i∈range n,stepMark lo up i*(∫ t in x i..x (i+1),f t))=
      ∫ t in x lo..x up,f t := by
  rw [sum_step_mark n lo up hup]
  apply intervalIntegral.sum_integral_adjacent_intervals_Ico hlu
  intro i hi
  apply hf.mono_set
  rw [Set.uIcc_of_le (hx hlu),Set.uIcc_of_le (hx (by omega : i ≤ i+1))]
  exact Set.Icc_subset_Icc (hx hi.1)
    (hx (by have := hi.2;omega))

noncomputable def rectangularPeriod (f : ℂ→ℂ) (σ a b u v : ℝ) : ℂ :=
  hEdge f σ a b u-hEdge f σ a b v+((σ:ℂ)*I)*(vEdge f σ b u v-vEdge f σ a u v)

/-- The named actual component is a TRUE four-edge rectangular period.
No arbitrary path homotopy or pole-simplicity assumption is involved. -/
theorem actual_pole_block_rectangular_period {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} {k : ℂ} {σ : ℝ}
    (hk : k∈P.F) (hσ : σ=1 ∨ σ= -1) (hs : 0 < σ*k.re)
    (G : StrictPoleBlock Q k σ) (p : Parity) (T X Y : ℝ) :
    componentHalfCycle P Q.n (poleMark P Q.n k σ) p σ T X Y=
      rectangularPeriod (integrand p ell hell σ T X Y) σ
        (xFine P Q.n G.left) (xFine P Q.n G.right)
        (yFine P Q.n G.bottom) (yFine P Q.n G.top) := by
  have hi := actual_pole_block_four_integrable hk hσ hs G p T X Y
  dsimp only at hi
  have h := actual_pole_block_discrete_cycle G p T X Y
  dsimp only [meshH,meshV] at h
  simp_rw [mul_sub,Finset.sum_sub_distrib] at h
  simp only [hEdge,vEdge] at h
  rw [step_integral_join _ (actual_grid_strict_mono Q).1.monotone _ _ _
      G.width_pos.le (by have := G.right_le;omega) _ hi.1,
    step_integral_join _ (actual_grid_strict_mono Q).1.monotone _ _ _
      G.width_pos.le (by have := G.right_le;omega) _ hi.2.1,
    step_integral_join _ (actual_grid_strict_mono Q).2.monotone _ _ _
      G.height_pos.le (by have := G.top_le;omega) _ hi.2.2.2,
    step_integral_join _ (actual_grid_strict_mono Q).2.monotone _ _ _
      G.height_pos.le (by have := G.top_le;omega) _ hi.2.2.1] at h
  exact h

theorem actual_opposite_component_zero {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η) {k : ℂ} {τ : ℝ}
    (hτ : τ=1 ∨ τ= -1) (hs : τ*k.re < 0) (p : Parity) (T X Y : ℝ) :
    componentHalfCycle P Q.n (poleMark P Q.n k τ) p τ T X Y=0 := by
  have hw : ∀ i < Q.n+1,∀ j < Q.n+1,poleMark P Q.n k τ i j=0 := by
    intro i hi j hj
    have hn : k∉fineCell P Q.n τ i j := by
      intro hk
      have hg := fine_bounds P Q.n
      have hp := (cell_inside_outer hτ (hg.1 i hi).1 (hg.1 i hi).2.1 (hg.1 i hi).2.2
        (hg.2 j hj).1 (hg.2 j hj).2.1 (hg.2 j hj).2.2 hk).2
      linarith
    simp [poleMark,hn]
  unfold componentHalfCycle
  rw [exclusion_congr_cells _ _ _ (fun _ _ => 0) _ _ _ hw]
  simp [exclusionBoundary]

theorem actual_named_strict_pole_period {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    {P : ContourPlan ell hell c} {Q : Refinement P η} {k : ℂ} {σ : ℝ}
    (hk : k∈P.F) (hσ : σ=1 ∨ σ= -1) (hs : 0 < σ*k.re)
    (G : StrictPoleBlock Q k σ) (p : Parity) (T X Y : ℝ) :
    namedPoleCycle P Q.n k p T X Y=
      rectangularPeriod (integrand p ell hell σ T X Y) σ
        (xFine P Q.n G.left) (xFine P Q.n G.right)
        (yFine P Q.n G.bottom) (yFine P Q.n G.top) := by
  have hp := actual_pole_block_rectangular_period hk hσ hs G p T X Y
  unfold namedPoleCycle
  rcases hσ with rfl|rfl
  · rw [actual_opposite_component_zero Q (Or.inr rfl) (by simpa using neg_neg_of_pos hs) p T X Y,add_zero]
    exact hp
  · rw [actual_opposite_component_zero Q (Or.inl rfl) (by simpa using neg_neg_of_pos hs) p T X Y,zero_add]
    exact hp

end RWZ.SpectralContourRefinement
