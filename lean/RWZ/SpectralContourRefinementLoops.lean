import RWZ.SpectralContourRefinementBoundary
import RWZ.ActualFiniteSpectralContourLoops

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset ActualFiniteSpectralContour
open scoped Topology BigOperators

private theorem fine_endpoint_cell_zero (τ : ℂ→ℂ) (σ : ℝ) (x y : ℕ→ℝ) (i j : ℕ) :
    cellBoundary (endpointH τ σ x y) (endpointV τ σ x y) ((σ:ℂ)*I) i j=0 := by
  unfold cellBoundary endpointH endpointV
  ring_nf
  simp [I_sq]

private theorem fine_exclusion_complement (H V a : ℕ→ℕ→ℂ) (q : ℂ) (m n : ℕ) :
    exclusionBoundary H V (fun i j => 1-a i j) q m n= -exclusionBoundary H V a q m n := by
  have hn (a b : ℂ) : (1-a)-(1-b)= -(a-b) := by ring
  simp only [exclusionBoundary]
  simp_rw [hn,neg_mul,Finset.sum_neg_distrib,mul_neg]
  ring

theorem fine_endpoint_exclusion (ell : ℕ) (hell : 2≤ell) {c : ℝ} (P : ContourPlan ell hell c) {η : ℝ} {n : ℕ} (hf : Fine P η n)
    (τ : ℂ→ℂ) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    let x := xFine P n
    let y := yFine P n
    exclusionBoundary (endpointH τ σ x y) (endpointV τ σ x y) (meshWeight P.F P.ε σ x y) ((σ:ℂ)*I) n n=
      ((σ:ℂ)*I)*(∑ j∈range (n+1),(1-meshWeight P.F P.ε σ x y 0 j)*endpointV τ σ x y 0 j) := by
  let x := xFine P n
  let y := yFine P n
  let a := meshWeight P.F P.ε σ x y
  let H := endpointH τ σ x y
  let V := endpointV τ σ x y
  have hw := fine_boundary_weights P hf hσ
  have h := weighted_mesh_boundary H V (fun i j => 1-a i j) ((σ:ℂ)*I) n n
  have hz : (∑ i∈range (n+1),∑ j∈range (n+1),(1-a i j)*cellBoundary H V ((σ:ℂ)*I) i j)=0 := by
    simp only [H,V,fine_endpoint_cell_zero,mul_zero,sum_const_zero]
  have hT : (∑ i∈range (n+1),(1-a i n)*H i (n+1))=0 := by
    apply sum_eq_zero
    intro i hi
    rw [show a i n=1 from hw.1 i (mem_range.mp hi),sub_self,zero_mul]
  have hB : (∑ i∈range (n+1),(1-a i 0)*H i 0)=0 := by
    apply sum_eq_zero
    intro i hi
    rw [show a i 0=1 from hw.2.1 i (mem_range.mp hi),sub_self,zero_mul]
  have hO : (∑ j∈range (n+1),(1-a n j)*V (n+1) j)=0 := by
    apply sum_eq_zero
    intro j hj
    rw [show a n j=1 from hw.2.2 j (mem_range.mp hj),sub_self,zero_mul]
  rw [hz,hT,hB,hO,fine_exclusion_complement] at h
  linear_combination h

theorem fine_excluded_loops_endpoint_balance (ell : ℕ) (hell : 2≤ell) {c : ℝ}
    (P : ContourPlan ell hell c) {η : ℝ} {n : ℕ} (hf : Fine P η n) (τ : ℂ→ℂ) :
    let x := xFine P n
    let y := yFine P n
    exclusionBoundary (endpointH τ 1 x y) (endpointV τ 1 x y) (meshWeight P.F P.ε 1 x y) I n n+
      exclusionBoundary (endpointH τ (-1) x y) (endpointV τ (-1) x y) (meshWeight P.F P.ε (-1) x y) (-I) n n=0 := by
  have hp := fine_endpoint_exclusion ell hell P hf τ (Or.inl rfl)
  have hm := fine_endpoint_exclusion ell hell P hf τ (Or.inr rfl)
  dsimp only at hp hm
  simp only [Complex.ofReal_one,Complex.ofReal_neg,one_mul,neg_mul] at hp hm
  dsimp only
  rw [hp,hm]
  simp_rw [←mesh_weight_axis]
  simp only [endpointV,xFine,affine_grid_zero,point,mul_zero,Complex.ofReal_zero,zero_add]
  ring


end RWZ.SpectralContourRefinement
