import RWZ.SpectralContourRefinementMask

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

noncomputable def exclusionAdd (H V : ℕ→ℕ→ℂ) (q : ℂ) (m n : ℕ) :
    (ℕ→ℕ→ℂ) →+ ℂ where
  toFun a := exclusionBoundary H V a q m n
  map_zero' := by simp [exclusionBoundary]
  map_add' a b := by
    simp only [exclusionBoundary,Pi.add_apply,add_sub_add_comm,add_mul,sum_add_distrib,mul_add]
    ring

theorem exclusion_constant_one (H V : ℕ→ℕ→ℂ) (q : ℂ) (m n : ℕ) :
    exclusionBoundary H V (fun _ _ => 1) q m n=0 := by simp [exclusionBoundary]

theorem exclusion_congr_cells (H V a b : ℕ→ℕ→ℂ) (q : ℂ) (m n : ℕ)
    (hab : ∀ i < m+1,∀ j < n+1,a i j=b i j) :
    exclusionBoundary H V a q m n=exclusionBoundary H V b q m n := by
  unfold exclusionBoundary
  congr 1
  · apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [hab i (mem_range.mp hi) j (by have := mem_range.mp hj;omega),
      hab i (mem_range.mp hi) (j+1) (by have := mem_range.mp hj;omega)]
  · congr 1
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro i hi
    rw [hab (i+1) (by have := mem_range.mp hi;omega) j (mem_range.mp hj),
      hab i (by have := mem_range.mp hi;omega) j (mem_range.mp hj)]

noncomputable def componentHalfCycle {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) (a : ℕ→ℕ→ℂ)
    (p : Parity) (σ T X Y : ℝ) : ℂ :=
  -exclusionBoundary
    (meshH (integrand p ell hell σ T X Y) σ (xFine P n) (yFine P n))
    (meshV (integrand p ell hell σ T X Y) σ (xFine P n) (yFine P n)) a ((σ:ℂ)*I) n n

noncomputable def namedOriginCycle {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) (p : Parity) (T X Y : ℝ) : ℂ :=
  componentHalfCycle P n (originMark P n 1) p 1 T X Y+
    componentHalfCycle P n (originMark P n (-1)) p (-1) T X Y

/-- Strict-bank points have one closed rectangle. Axis points retain the
TWO separate bank half-rectangle shells, without adding a spurious cut edge. -/
noncomputable def namedPoleCycle {ell : ℕ} {hell : 2≤ell} {c : ℝ}
    (P : ContourPlan ell hell c) (n : ℕ) (k : ℂ) (p : Parity) (T X Y : ℝ) : ℂ :=
  componentHalfCycle P n (poleMark P n k 1) p 1 T X Y+
    componentHalfCycle P n (poleMark P n k (-1)) p (-1) T X Y

theorem actual_half_component_decomposition {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η) (p : Parity)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) (T X Y : ℝ) :
    exclusionBoundary
      (meshH (integrand p ell hell σ T X Y) σ (xFine P Q.n) (yFine P Q.n))
      (meshV (integrand p ell hell σ T X Y) σ (xFine P Q.n) (yFine P Q.n))
      (meshWeight P.F P.ε σ (xFine P Q.n) (yFine P Q.n)) ((σ:ℂ)*I) Q.n Q.n=
      componentHalfCycle P Q.n (originMark P Q.n σ) p σ T X Y+
        ∑ k∈P.F,componentHalfCycle P Q.n (poleMark P Q.n k σ) p σ T X Y := by
  classical
  let H := meshH (integrand p ell hell σ T X Y) σ (xFine P Q.n) (yFine P Q.n)
  let V := meshV (integrand p ell hell σ T X Y) σ (xFine P Q.n) (yFine P Q.n)
  let L := exclusionAdd H V ((σ:ℂ)*I) Q.n Q.n
  have he := exclusion_congr_cells H V
    (meshWeight P.F P.ε σ (xFine P Q.n) (yFine P Q.n))
    (fun i j => 1-originMark P Q.n σ i j-∑ k∈P.F,poleMark P Q.n k σ i j)
    ((σ:ℂ)*I) Q.n Q.n (fun i hi j hj => actual_mask_decomposition Q hσ hi hj)
  have hf : (fun i j => 1-originMark P Q.n σ i j-∑ k∈P.F,poleMark P Q.n k σ i j)=
      (fun _ _ => (1:ℂ))-originMark P Q.n σ-∑ k∈P.F,poleMark P Q.n k σ := by
    ext i j
    simp
  rw [hf] at he
  have hL : L (fun _ _ => 1)=0 := exclusion_constant_one H V _ _ _
  change _= -(L (originMark P Q.n σ))+
    ∑ k∈P.F,-(L (poleMark P Q.n k σ))
  rw [he]
  change L ((fun _ _ => 1)-originMark P Q.n σ-∑ k∈P.F,poleMark P Q.n k σ)=_
  simp only [map_sub,map_sum,hL,zero_sub,Finset.sum_neg_distrib]
  ring

/-- ALL removed chains, term by term, on one physical fine mesh. -/
theorem actual_named_component_decomposition {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    {P : ContourPlan ell hell c} (Q : Refinement P η) (p : Parity) (T X Y : ℝ) :
    fineExcludedLoops P Q.n p T X Y=
      namedOriginCycle P Q.n p T X Y+∑ k∈P.F,namedPoleCycle P Q.n k p T X Y := by
  have hp := actual_half_component_decomposition Q p (Or.inl rfl) T X Y
  have hm := actual_half_component_decomposition Q p (Or.inr rfl) T X Y
  simp only [Complex.ofReal_one,Complex.ofReal_neg,one_mul,neg_mul] at hp hm
  unfold fineExcludedLoops namedOriginCycle namedPoleCycle
  rw [hp,hm]
  rw [Finset.sum_add_distrib]
  ring

/-- One connected actual finite contour, with EVERY removed component
now named individually. Cut-axis components keep both physical sheets. -/
theorem actual_named_components_finite_identity {ell : ℕ} {hell : 2≤ell} {c η : ℝ}
    (hc : 0<c) {P : ContourPlan ell hell c} (Q : Refinement P η)
    (p : Parity) (T X Y : ℝ) :
    (2*Real.pi:ℂ)*finiteBromwich p ell hell c hc P.R T X Y+
      outerBoundary ell hell P p T X Y+namedOriginCycle P Q.n p T X Y+
      (∑ k∈P.F,namedPoleCycle P Q.n k p T X Y)+I*fineRemainingCut P Q.n p T X Y=0 := by
  have h := actual_fine_plan_spectral_identity ell hell c hc P Q.fine p T X Y
  rw [actual_named_component_decomposition Q p T X Y] at h
  linear_combination h

end RWZ.SpectralContourRefinement
