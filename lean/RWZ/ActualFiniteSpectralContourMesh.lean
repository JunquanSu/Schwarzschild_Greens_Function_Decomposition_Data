import Mathlib.Analysis.Complex.CauchyIntegral

namespace RWZ.ActualFiniteSpectralContour
open Finset Complex
open scoped BigOperators

/-- Discrete integration by parts. There are n+1 cells and n interior
edges; no geometry or integral identity is assumed. -/
theorem weighted_forward (n : ℕ) (a h : ℕ→ℂ) :
    (∑ j ∈ range (n+1), a j*(h (j+1)-h j)) =
      a n*h (n+1)-a 0*h 0+∑ j ∈ range n, (a j-a (j+1))*h (j+1) := by
  induction n with
  | zero => simp [mul_sub]
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ]
    ring

theorem weighted_backward (n : ℕ) (a v : ℕ→ℂ) :
    (∑ i ∈ range (n+1), a i*(v i-v (i+1))) =
      a 0*v 0-a n*v (n+1)+∑ i ∈ range n, (a (i+1)-a i)*v (i+1) := by
  induction n with
  | zero => simp [mul_sub]
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ]
    ring

/-- CW physical cell: horizontal top runs rightward, bottom leftward;
q=i on the right bank and q=-i on the reflected left bank. The latter
sign is derived from the actual k=-r+i*y parameterization downstream. -/
noncomputable def cellBoundary (H V : ℕ→ℕ→ℂ) (q : ℂ) (i j : ℕ) : ℂ :=
  H i (j+1)-H i j+q*(V i j-V (i+1) j)

/-- Explicit INTERNAL boundary edges of all deleted mesh components.
When a is the safe-cell indicator these are CCW around the holes.
Zero coefficients do not represent a retained contour segment. -/
noncomputable def exclusionBoundary (H V a : ℕ→ℕ→ℂ) (q : ℂ) (m n : ℕ) : ℂ :=
  (∑ i ∈ range (m+1), ∑ j ∈ range n, (a i j-a i (j+1))*H i (j+1))+
    q*(∑ j ∈ range (n+1), ∑ i ∈ range m, (a (i+1) j-a i j)*V (i+1) j)

/-- Finite holed-mesh boundary theorem, proved by two telescoping sums.
It retains every exclusion edge; no deleted-boundary vanishing input. -/
theorem weighted_mesh_boundary (H V a : ℕ→ℕ→ℂ) (q : ℂ) (m n : ℕ) :
    (∑ i ∈ range (m+1), ∑ j ∈ range (n+1), a i j*cellBoundary H V q i j) =
      (∑ i ∈ range (m+1), a i n*H i (n+1))-
      (∑ i ∈ range (m+1), a i 0*H i 0)+
      q*((∑ j ∈ range (n+1), a 0 j*V 0 j)-
        (∑ j ∈ range (n+1), a m j*V (m+1) j))+
      exclusionBoundary H V a q m n := by
  have hh : (∑ i ∈ range (m+1), ∑ j ∈ range (n+1), a i j*(H i (j+1)-H i j)) =
      (∑ i ∈ range (m+1), a i n*H i (n+1))-
      (∑ i ∈ range (m+1), a i 0*H i 0)+
      ∑ i ∈ range (m+1), ∑ j ∈ range n, (a i j-a i (j+1))*H i (j+1) := by
    simp_rw [weighted_forward,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  have hv : (∑ j ∈ range (n+1), ∑ i ∈ range (m+1), a i j*(V i j-V (i+1) j)) =
      (∑ j ∈ range (n+1), a 0 j*V 0 j)-
      (∑ j ∈ range (n+1), a m j*V (m+1) j)+
      ∑ j ∈ range (n+1), ∑ i ∈ range m, (a (i+1) j-a i j)*V (i+1) j := by
    simp_rw [weighted_backward,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  calc
    _ = (∑ i ∈ range (m+1), ∑ j ∈ range (n+1), a i j*(H i (j+1)-H i j))+
        q*(∑ j ∈ range (n+1), ∑ i ∈ range (m+1), a i j*(V i j-V (i+1) j)) := by
      simp only [cellBoundary,mul_add,Finset.sum_add_distrib]
      rw [Finset.sum_comm (f:=fun i j => a i j*(q*(V i j-V (i+1) j)))]
      simp only [←mul_assoc,mul_right_comm,Finset.mul_sum]
      congr 1
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro i hi
      ring
    _ = _ := by rw [hh,hv]; unfold exclusionBoundary; ring

/-- The literal finite Cauchy identity after all internal cancellations.
The three outer-boundary indicators equal1; the remaining axis indicator
is left in the formula so deleted cut segments are never integrated. -/
theorem safe_mesh_identity (H V a : ℕ→ℕ→ℂ) (q : ℂ) (m n : ℕ)
    (htop : ∀ i<m+1, a i n=1) (hbottom : ∀ i<m+1, a i 0=1)
    (houter : ∀ j<n+1, a m j=1)
    (hcells : ∀ i<m+1, ∀ j<n+1, a i j*cellBoundary H V q i j=0) :
    (∑ i ∈ range (m+1), H i (n+1))-
      (∑ i ∈ range (m+1), H i 0)-q*(∑ j ∈ range (n+1), V (m+1) j)+
      q*(∑ j ∈ range (n+1), a 0 j*V 0 j)+exclusionBoundary H V a q m n=0 := by
  have h := weighted_mesh_boundary H V a q m n
  have hz : (∑ i ∈ range (m+1), ∑ j ∈ range (n+1), a i j*cellBoundary H V q i j)=0 := by
    apply sum_eq_zero
    intro i hi
    exact sum_eq_zero (fun j hj => hcells i (mem_range.mp hi) j (mem_range.mp hj))
  rw [hz] at h
  have hT : (∑ i ∈ range (m+1), a i n*H i (n+1))=∑ i ∈ range (m+1), H i (n+1) :=
    sum_congr rfl (fun i hi => by rw [htop i (mem_range.mp hi),one_mul])
  have hB : (∑ i ∈ range (m+1), a i 0*H i 0)=∑ i ∈ range (m+1), H i 0 :=
    sum_congr rfl (fun i hi => by rw [hbottom i (mem_range.mp hi),one_mul])
  have hO : (∑ j ∈ range (n+1), a m j*V (m+1) j)=∑ j ∈ range (n+1), V (m+1) j :=
    sum_congr rfl (fun j hj => by rw [houter j (mem_range.mp hj),one_mul])
  rw [hT,hB,hO] at h
  linear_combination -h

end RWZ.ActualFiniteSpectralContour
