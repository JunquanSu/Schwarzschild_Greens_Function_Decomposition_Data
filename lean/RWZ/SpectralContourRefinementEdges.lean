import RWZ.SpectralContourRefinementBoundary

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

/-- The fine finite sums really join into the SAME physical outer paths. -/
theorem actual_fine_joined_bank_identity {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    (P : ContourPlan ell hell c) {n : ℕ} (hf : Fine P η n) (p : Parity)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) :
    let f := integrand p ell hell σ T X Y
    hEdge f σ 0 P.R c-hEdge f σ 0 P.R (-P.R)-((σ:ℂ)*I)*vEdge f σ P.R (-P.R) c+
      ((σ:ℂ)*I)*(∑ j ∈ range (n+1),meshWeight P.F P.ε σ (xFine P n) (yFine P n) 0 j*
        meshV f σ (xFine P n) (yFine P n) 0 j)+
      exclusionBoundary (meshH f σ (xFine P n) (yFine P n))
        (meshV f σ (xFine P n) (yFine P n))
        (meshWeight P.F P.ε σ (xFine P n) (yFine P n)) ((σ:ℂ)*I) n n=0 := by
  let f := integrand p ell hell σ T X Y
  have hw := fine_boundary_weights P hf hσ
  have hx0 : xFine P n 0=0 := affine_grid_zero 0 P.R n
  have hxN : xFine P n (n+1)=P.R := affine_grid_end 0 P.R n
  have hy0 : yFine P n 0= -P.R := affine_grid_zero (-P.R) c n
  have hyN : yFine P n (n+1)=c := affine_grid_end (-P.R) c n
  have htop : (∑ i ∈ range (n+1),meshH f σ (xFine P n) (yFine P n) i (n+1))=hEdge f σ 0 P.R c := by
    have hi (i : ℕ) (hi : i<n+1) :=
      (actual_fine_cell_edges P n p hσ T X Y hi (by omega : n<n+1) (hw.1 i hi)).2.1
    have h := intervalIntegral.sum_integral_adjacent_intervals (a:=xFine P n) (n:=n+1)
      (show ∀ i<n+1,IntervalIntegrable (fun r => f (point σ r c)) volume (xFine P n i) (xFine P n (i+1)) from
        fun i hi' => by simpa only [hyN] using hi i hi')
    simpa only [meshH,hEdge,hyN,hx0,hxN] using h
  have hbottom : (∑ i ∈ range (n+1),meshH f σ (xFine P n) (yFine P n) i 0)=hEdge f σ 0 P.R (-P.R) := by
    have hi (i : ℕ) (hi : i<n+1) :=
      (actual_fine_cell_edges P n p hσ T X Y hi (by omega : 0<n+1) (hw.2.1 i hi)).1
    have h := intervalIntegral.sum_integral_adjacent_intervals (a:=xFine P n) (n:=n+1)
      (show ∀ i<n+1,IntervalIntegrable (fun r => f (point σ r (-P.R))) volume (xFine P n i) (xFine P n (i+1)) from
        fun i hi' => by simpa only [hy0] using hi i hi')
    simpa only [meshH,hEdge,hy0,hx0,hxN] using h
  have houter : (∑ j ∈ range (n+1),meshV f σ (xFine P n) (yFine P n) (n+1) j)=vEdge f σ P.R (-P.R) c := by
    have hi (j : ℕ) (hj : j<n+1) :=
      (actual_fine_cell_edges P n p hσ T X Y (by omega : n<n+1) hj (hw.2.2 j hj)).2.2.2
    have h := intervalIntegral.sum_integral_adjacent_intervals (a:=yFine P n) (n:=n+1)
      (show ∀ j<n+1,IntervalIntegrable (fun t => f (point σ P.R t)) volume (yFine P n j) (yFine P n (j+1)) from
        fun j hj => by simpa only [hxN] using hi j hj)
    simpa only [meshV,vEdge,hxN,hy0,hyN] using h
  have h := actual_fine_bank_identity P hf p hσ T X Y
  dsimp only at h ⊢
  change (∑ i ∈ range (n+1),meshH f σ (xFine P n) (yFine P n) i (n+1))-
    (∑ i ∈ range (n+1),meshH f σ (xFine P n) (yFine P n) i 0)-
    ((σ:ℂ)*I)*(∑ j ∈ range (n+1),meshV f σ (xFine P n) (yFine P n) (n+1) j)+_+_=0 at h
  rw [htop,hbottom,houter] at h
  exact h

end RWZ.SpectralContourRefinement
