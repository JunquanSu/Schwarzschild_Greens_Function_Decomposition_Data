import RWZ.SpectralContourRefinementEdges
import RWZ.SpectralContourRefinementCut

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

noncomputable def fineExcludedLoops {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) (p : Parity) (T X Y : ℝ) : ℂ :=
  exclusionBoundary (meshH (integrand p ell hell 1 T X Y) 1 (xFine P n) (yFine P n))
    (meshV (integrand p ell hell 1 T X Y) 1 (xFine P n) (yFine P n))
    (meshWeight P.F P.ε 1 (xFine P n) (yFine P n)) I n n+
  exclusionBoundary (meshH (integrand p ell hell (-1) T X Y) (-1) (xFine P n) (yFine P n))
    (meshV (integrand p ell hell (-1) T X Y) (-1) (xFine P n) (yFine P n))
    (meshWeight P.F P.ε (-1) (xFine P n) (yFine P n)) (-I) n n

/-- SAME finite Bromwich/outer paths, arbitrarily fine actual two-bank
mesh, genuine remaining physical cut integrals and ALL CCW hole edges. -/
theorem actual_fine_plan_spectral_identity (ell : ℕ) (hell : 2≤ell) (c : ℝ) (hc : 0<c)
    (P : ContourPlan ell hell c) {η : ℝ} {n : ℕ} (hf : Fine P η n)
    (p : Parity) (T X Y : ℝ) :
    (2*Real.pi:ℂ)*finiteBromwich p ell hell c hc P.R T X Y+
      outerBoundary ell hell P p T X Y+fineExcludedLoops P n p T X Y+
      I*fineRemainingCut P n p T X Y=0 := by
  have hp := actual_fine_joined_bank_identity P hf p (Or.inl rfl) T X Y
  have hm := actual_fine_joined_bank_identity P hf p (Or.inr rfl) T X Y
  dsimp only at hp hm
  simp only [Complex.ofReal_one,Complex.ofReal_neg,one_mul,neg_mul] at hp hm
  have htop := actual_paired_top_bromwich p ell hell c hc P.R T X Y
  have hcut : (∑ j ∈ range (n+1),meshWeight P.F P.ε 1 (xFine P n) (yFine P n) 0 j*
      meshV (integrand p ell hell 1 T X Y) 1 (xFine P n) (yFine P n) 0 j)-
    (∑ j ∈ range (n+1),meshWeight P.F P.ε (-1) (xFine P n) (yFine P n) 0 j*
      meshV (integrand p ell hell (-1) T X Y) (-1) (xFine P n) (yFine P n) 0 j)=
      fineRemainingCut P n p T X Y := by
    simp_rw [←mesh_weight_axis P.F P.ε (xFine P n) (yFine P n)]
    simp only [meshV,xFine,affine_grid_zero]
    rw [←Finset.sum_sub_distrib]
    simp_rw [←mul_sub]
    exact fine_actual_axis_jump_sum ell hell P n p T X Y
  unfold outerBoundary fineExcludedLoops
  linear_combination hp+hm-htop-I*hcut

/-- Exact global chain restoration: the change of cut integral is
retained explicitly when the coarse deleted chain is replaced by a fine
one. No individual pole loop or swallowed regular segment is discarded. -/
theorem actual_coarse_fine_boundary_difference (ell : ℕ) (hell : 2≤ell) (c : ℝ) (hc : 0<c)
    (P : ContourPlan ell hell c) {η : ℝ} {n : ℕ} (hf : Fine P η n)
    (p : Parity) (T X Y : ℝ) :
    excludedLoops ell hell P p T X Y-fineExcludedLoops P n p T X Y=
      I*(fineRemainingCut P n p T X Y-remainingCut ell hell P p T X Y) := by
  have hfine := actual_fine_plan_spectral_identity ell hell c hc P hf p T X Y
  have hcoarse := actual_plan_spectral_identity ell hell c hc P p T X Y
  linear_combination hcoarse-hfine

end RWZ.SpectralContourRefinement
