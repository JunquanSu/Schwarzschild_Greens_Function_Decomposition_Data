import RWZ.SpectralContourRefinementAxisTrace

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

/-- Literal common-endpoint atom of the ACTUAL two physical bank traces.
The clipping partitions both grids; it does not suppose one is nested. -/
noncomputable def actualCommonAtom {ell : ℕ} {hell : 2 ≤ ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) (p : Parity) (T X Y : ℝ) (i j : ℕ) : ℂ :=
  commonPiece (axisTrace p ell hell T X Y)
    (yGrid P.ε P.R c P.δ i) (yGrid P.ε P.R c P.δ (i+1))
    (yFine P n j) (yFine P n (j+1))

noncomputable def actualSignedRestoredCut {ell : ℕ} {hell : 2 ≤ ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) (p : Parity) (T X Y : ℝ) : ℂ :=
  ∑ i∈range 5,∑ j∈range (n+1),
    (fineAxisWeight P n j-axisWeight ell hell P i)*actualCommonAtom P n p T X Y i j

theorem actual_common_partition_geometry {ell : ℕ} {hell : 2 ≤ ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) :
    (∀ i < 5,yGrid P.ε P.R c P.δ i ≤ yGrid P.ε P.R c P.δ (i+1) ∧
      yFine P n 0 ≤ yGrid P.ε P.R c P.δ i ∧ yGrid P.ε P.R c P.δ (i+1) ≤ yFine P n (n+1)) ∧
    (∀ j < n+1,yFine P n j ≤ yFine P n (j+1) ∧
      yGrid P.ε P.R c P.δ 0 ≤ yFine P n j ∧ yFine P n (j+1) ≤ yGrid P.ε P.R c P.δ 5) := by
  have hc := fixed_grid_bounds P.ε_pos P.δ_pos P.δ_R P.δ_c
  have hf := fine_bounds P n
  constructor
  · intro i hi
    simpa only [yFine,affine_grid_zero,affine_grid_end] using
      And.intro (hc.2 i hi).2.1 (And.intro (hc.2 i hi).1 (hc.2 i hi).2.2)
  · intro j hj
    simpa only [yGrid,ite_true,ite_false] using
      And.intro (hf.2 j hj).2.1 (And.intro (hf.2 j hj).1 (hf.2 j hj).2.2)

/-- Actual termwise coarse/fine cut restoration. Both positive and
negative changed coefficients are retained. No whole middle-cut L1 is input. -/
theorem actual_signed_cut_restoration {ell : ℕ} {hell : 2 ≤ ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) (p : Parity) (T X Y : ℝ) :
    fineRemainingCut P n p T X Y-remainingCut ell hell P p T X Y=
      actualSignedRestoredCut P n p T X Y := by
  have hg := actual_common_partition_geometry P n
  have h := signed_common_partition (axisTrace p ell hell T X Y)
    (yGrid P.ε P.R c P.δ) (yFine P n) (axisWeight ell hell P) (fineAxisWeight P n) 5 (n+1)
    hg.1 hg.2
    (fun i hi hn => actual_coarse_axis_trace_integrable P p T X Y hi hn)
    (fun j hj hn => actual_fine_axis_trace_integrable P n p T X Y hj hn)
  rw [actual_fine_axis_trace_sum P n p T X Y,actual_coarse_axis_trace_sum P p T X Y] at h
  exact h

/-- EVERY atom with a nonzero changed coefficient is genuinely L1;
atoms through a removed singular interval have coefficient zero. -/
theorem actual_nonzero_common_atom_integrable {ell : ℕ} {hell : 2 ≤ ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) (p : Parity) (T X Y : ℝ)
    {i j : ℕ} (hi : i < 5) (hj : j < n+1)
    (hn : fineAxisWeight P n j-axisWeight ell hell P i≠0) :
    IntervalIntegrable (axisTrace p ell hell T X Y) volume
      (clip (yGrid P.ε P.R c P.δ i) (yGrid P.ε P.R c P.δ (i+1)) (yFine P n j))
      (clip (yGrid P.ε P.R c P.δ i) (yGrid P.ε P.R c P.δ (i+1)) (yFine P n (j+1))) := by
  have hg := actual_common_partition_geometry P n
  exact signed_common_piece_integrable (axisTrace p ell hell T X Y)
    (yGrid P.ε P.R c P.δ) (yFine P n) (axisWeight ell hell P) (fineAxisWeight P n) 5 (n+1)
    (fun i hi => (hg.1 i hi).1) (fun j hj => (hg.2 j hj).1)
    (fun i hi hn => actual_coarse_axis_trace_integrable P p T X Y hi hn)
    (fun j hj hn => actual_fine_axis_trace_integrable P n p T X Y hj hn) hi hj hn

/-- Restored literal global finite path equation. Named pole rectangles,
origin and both-bank cut data all refer to the SAME physical integrand. -/
theorem actual_named_restored_finite_identity {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    (hc : 0 < c) {P : ContourPlan ell hell c} (Q : Refinement P η)
    (p : Parity) (T X Y : ℝ) :
    (2*Real.pi:ℂ)*finiteBromwich p ell hell c hc P.R T X Y+
      outerBoundary ell hell P p T X Y+namedOriginCycle P Q.n p T X Y+
      (∑ k∈P.F,namedPoleCycle P Q.n k p T X Y)+
      I*(remainingCut ell hell P p T X Y+actualSignedRestoredCut P Q.n p T X Y)=0 := by
  have h := actual_named_components_finite_identity hc Q p T X Y
  have hr := actual_signed_cut_restoration P Q.n p T X Y
  linear_combination h-I*hr

theorem actual_coarse_named_restoration {ell : ℕ} {hell : 2 ≤ ell} {c η : ℝ}
    (hc : 0 < c) {P : ContourPlan ell hell c} (Q : Refinement P η)
    (p : Parity) (T X Y : ℝ) :
    excludedLoops ell hell P p T X Y-namedOriginCycle P Q.n p T X Y-
      (∑ k∈P.F,namedPoleCycle P Q.n k p T X Y)=I*actualSignedRestoredCut P Q.n p T X Y := by
  have h := actual_coarse_fine_boundary_difference ell hell c hc P Q.fine p T X Y
  rw [actual_named_component_decomposition Q p T X Y,actual_signed_cut_restoration P Q.n p T X Y] at h
  linear_combination h

end RWZ.SpectralContourRefinement
