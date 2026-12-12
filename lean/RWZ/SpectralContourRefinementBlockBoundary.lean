import RWZ.SpectralContourRefinementCycle

namespace RWZ.SpectralContourRefinement
open Set Filter Complex Finset MeasureTheory ActualFiniteSpectralContour
open scoped Topology BigOperators

noncomputable def stepMark (lo up i : ℕ) : ℂ := if lo ≤ i ∧ i < up then 1 else 0

theorem step_mark_jump (lo up : ℕ) (hlu : lo < up) (i : ℕ) :
    stepMark lo up (i+1)-stepMark lo up i=
      (if i+1=lo then 1 else 0)-(if i+1=up then 1 else 0) := by
  simp only [stepMark]
  split_ifs <;> first | omega | norm_num

theorem edge_delta_sum (n k : ℕ) (hk : k ≤ n) (f : ℕ→ℂ) :
    (∑ j∈range n,(if j+1=k then (1:ℂ) else 0)*f (j+1))=
      if k=0 then 0 else f k := by
  classical
  by_cases hz : k=0
  · subst k
    simp
  · rw [if_neg hz,sum_eq_single (k-1)]
    · have he : k-1+1=k := by omega
      simp [he]
    · intro j hj hne
      have he : j+1≠k := by omega
      simp [he]
    · intro hn
      have hm : k-1∈range n := mem_range.mpr (by omega)
      exact False.elim (hn hm)

theorem block_transition_sum (n lo up : ℕ) (hlu : lo < up) (hup : up ≤ n) (f : ℕ→ℂ) :
    (∑ i∈range n,(stepMark lo up (i+1)-stepMark lo up i)*f (i+1))=
      (if lo=0 then 0 else f lo)-f up := by
  simp_rw [step_mark_jump lo up hlu,sub_mul]
  rw [sum_sub_distrib,edge_delta_sum n lo (by omega),edge_delta_sum n up hup,
    if_neg (by omega : up≠0)]

/-- Exact discrete boundary of one rectangular block. The axial edge is
omitted precisely when L=0, retaining a bank half-shell in that case. -/
theorem block_exclusion_boundary (H V : ℕ→ℕ→ℂ) (q : ℂ) (n L U B D : ℕ)
    (hLU : L < U) (hUn : U ≤ n) (hBV : B < D) (hDn : D ≤ n) :
    -exclusionBoundary H V (fun i j => stepMark L U i*stepMark B D j) q n n=
      (∑ i∈range (n+1),stepMark L U i*((if B=0 then 0 else H i B)-H i D))+
      q*(∑ j∈range (n+1),stepMark B D j*(V U j-(if L=0 then 0 else V L j))) := by
  have hh (i : ℕ) :
      (∑ j∈range n,(stepMark L U i*stepMark B D j-stepMark L U i*stepMark B D (j+1))*H i (j+1))=
      stepMark L U i*(H i D-(if B=0 then 0 else H i B)) := by
    have he := block_transition_sum n B D hBV hDn (H i)
    calc
      _ = -(stepMark L U i)*(∑ j∈range n,(stepMark B D (j+1)-stepMark B D j)*H i (j+1)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j hj
        ring
      _ = _ := by rw [he];ring
  have hv (j : ℕ) :
      (∑ i∈range n,(stepMark L U (i+1)*stepMark B D j-stepMark L U i*stepMark B D j)*V (i+1) j)=
      stepMark B D j*((if L=0 then 0 else V L j)-V U j) := by
    have he := block_transition_sum n L U hLU hUn (fun i => V i j)
    calc
      _ = stepMark B D j*(∑ i∈range n,(stepMark L U (i+1)-stepMark L U i)*V (i+1) j) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        ring
      _ = _ := by rw [he]
  simp only [exclusionBoundary,hh,hv]
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  ring

end RWZ.SpectralContourRefinement
