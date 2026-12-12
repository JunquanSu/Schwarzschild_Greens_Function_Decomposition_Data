import RWZ.ActualFiniteSpectralContour

namespace RWZ.ActualFiniteSpectralContour
open Set Filter Metric Complex Finset
open scoped Topology BigOperators

noncomputable def endpointH (τ : ℂ→ℂ) (σ : ℝ) (x y : ℕ→ℝ) (i j : ℕ) : ℂ :=
  (σ:ℂ)*(τ (point σ (x (i+1)) (y j))-τ (point σ (x i) (y j)))
noncomputable def endpointV (τ : ℂ→ℂ) (σ : ℝ) (x y : ℕ→ℝ) (i j : ℕ) : ℂ :=
  -I*(τ (point σ (x i) (y (j+1)))-τ (point σ (x i) (y j)))

private theorem endpoint_cell_zero (τ : ℂ→ℂ) (σ : ℝ) (x y : ℕ→ℝ) (i j : ℕ) :
    cellBoundary (endpointH τ σ x y) (endpointV τ σ x y) ((σ:ℂ)*I) i j=0 := by
  unfold cellBoundary endpointH endpointV
  ring_nf
  simp [I_sq]

private theorem exclusion_complement (H V a : ℕ→ℕ→ℂ) (q : ℂ) (m n : ℕ) :
    exclusionBoundary H V (fun i j => 1-a i j) q m n= -exclusionBoundary H V a q m n := by
  have hn (a b : ℂ) : (1-a)-(1-b)= -(a-b) := by ring
  simp only [exclusionBoundary]
  simp_rw [hn,neg_mul,Finset.sum_neg_distrib,mul_neg]
  ring

private theorem endpoint_exclusion (ell : ℕ) (hell : 2≤ell) {c : ℝ} (P : ContourPlan ell hell c)
    (τ : ℂ→ℂ) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    let x := xGrid P.ε P.R P.δ
    let y := yGrid P.ε P.R c P.δ
    exclusionBoundary (endpointH τ σ x y) (endpointV τ σ x y) (meshWeight P.F P.ε σ x y) ((σ:ℂ)*I) 2 4=
      ((σ:ℂ)*I)*(∑ j∈range 5,(1-meshWeight P.F P.ε σ x y 0 j)*endpointV τ σ x y 0 j) := by
  let x := xGrid P.ε P.R P.δ
  let y := yGrid P.ε P.R c P.δ
  let a := meshWeight P.F P.ε σ x y
  let H := endpointH τ σ x y
  let V := endpointV τ σ x y
  have hw := fixed_grid_boundary_weights P.F P.ε_pos P.δ_pos P.δ_R P.δ_c P.margin hσ
  have h := weighted_mesh_boundary H V (fun i j => 1-a i j) ((σ:ℂ)*I) 2 4
  have hz : (∑ i∈range 3,∑ j∈range 5,(1-a i j)*cellBoundary H V ((σ:ℂ)*I) i j)=0 := by
    simp only [H,V,endpoint_cell_zero,mul_zero,sum_const_zero]
  have hT : (∑ i∈range 3,(1-a i 4)*H i 5)=0 := by
    apply sum_eq_zero
    intro i hi
    rw [show a i 4=1 from hw.1 i (mem_range.mp hi),sub_self,zero_mul]
  have hB : (∑ i∈range 3,(1-a i 0)*H i 0)=0 := by
    apply sum_eq_zero
    intro i hi
    rw [show a i 0=1 from hw.2.1 i (mem_range.mp hi),sub_self,zero_mul]
  have hO : (∑ j∈range 5,(1-a 2 j)*V 3 j)=0 := by
    apply sum_eq_zero
    intro j hj
    rw [show a 2 j=1 from hw.2.2 j (mem_range.mp hj),sub_self,zero_mul]
  rw [hz,hT,hB,hO,exclusion_complement] at h
  linear_combination h

/-- Every vertex of the combined finite exclusion boundary has balanced
incoming/outgoing incidence: testing endpoints against ANY function tau
gives zero. This certifies a closed finite polygonal boundary chain,
allowing merged holes and touching vertices, without a Jordan/simple-loop
or small-circle-shrinking assumption. -/
theorem excluded_loops_endpoint_balance (ell : ℕ) (hell : 2≤ell) {c : ℝ}
    (P : ContourPlan ell hell c) (τ : ℂ→ℂ) :
    let x := xGrid P.ε P.R P.δ
    let y := yGrid P.ε P.R c P.δ
    exclusionBoundary (endpointH τ 1 x y) (endpointV τ 1 x y) (meshWeight P.F P.ε 1 x y) I 2 4+
      exclusionBoundary (endpointH τ (-1) x y) (endpointV τ (-1) x y) (meshWeight P.F P.ε (-1) x y) (-I) 2 4=0 := by
  have hp := endpoint_exclusion ell hell P τ (Or.inl rfl)
  have hm := endpoint_exclusion ell hell P τ (Or.inr rfl)
  dsimp only at hp hm
  simp only [Complex.ofReal_one,Complex.ofReal_neg,one_mul,neg_mul] at hp hm
  dsimp only
  rw [hp,hm]
  simp_rw [←mesh_weight_axis]
  simp only [endpointV,xGrid,ite_true,ite_false,point,mul_zero,Complex.ofReal_zero,zero_add]
  ring

end RWZ.ActualFiniteSpectralContour
