import RWZ.PhysicalQNMZerosCauchy

namespace RWZ.PhysicalQNMZeros
open Real Complex Set Filter Metric PhysicalQNM
open scoped Topology

/-- An automatic integer cutoff, including actual projector admission and
the contraction smallness threshold. This lemma has no physical-error input. -/
theorem index_cutoff (ell : ℕ) (R0 C : ℝ) :
    ∃N0 : ℕ, ∀n : ℕ, N0≤n →
      R0≤realCenter n ∧
      PhysicalIncidenceProjector.threshold .axial ell (height+2)≤realCenter n ∧
      1≤realCenter n ∧ C/Real.sqrt (realCenter n)≤1/32 := by
  let M := max R0 (max (PhysicalIncidenceProjector.threshold .axial ell (height+2))
    (max 1 ((32*C)^2)))
  obtain ⟨N0,hN0⟩ := exists_nat_gt (2*M)
  refine ⟨N0,?_⟩
  intro n hn
  have hnn : (N0:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have hM : M≤realCenter n := by unfold realCenter; linarith
  have h0 : R0≤realCenter n := (le_max_left _ _).trans hM
  have hP : PhysicalIncidenceProjector.threshold .axial ell (height+2)≤realCenter n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have h1 : 1≤realCenter n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  have hsq : (32*C)^2≤realCenter n :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM))
  have hsqrt : 32*C≤Real.sqrt (realCenter n) := Real.le_sqrt_of_sq_le hsq
  refine ⟨h0,hP,h1,?_⟩
  apply (div_le_iff₀ (Real.sqrt_pos.mpr (realCenter_pos n))).mpr
  nlinarith

end RWZ.PhysicalQNMZeros
