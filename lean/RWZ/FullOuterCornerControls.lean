import RWZ.FullOuterCornerPath

namespace RWZ.FullOuterCorner
open Real Complex Set Filter Metric ExteriorJost ActualFiniteSpectralContour
open SpectralContourCompletion PhysicalQNMZeros PhysicalQNM
open scoped Topology ComplexConjugate

theorem known_selected_same_index_outside (ell : ℕ) (hell : 2≤ell) (n : ℕ) :
    goodRadius n≤‖kPole ell hell n‖ := by
  have hn : ¬‖kPole ell hell n‖<goodRadius n := by
    rw [selected_good_circle_iff]
    exact Nat.lt_irrefl n
  exact le_of_not_gt hn

/-- A real physical countercontrol: deleting the depth condition would
include infinitely many actual source-W zeros outside the same circle. -/
theorem actual_without_depth_includes_physical_zeros (ell : ℕ) (hell : 2≤ell) :
    ∃N : ℕ,∀n : ℕ,N≤n →
      ContinuedUP.fullW .axial ell hell 1 (-I*kPole ell hell n)=0 ∧
      goodRadius n≤‖kPole ell hell n‖ := by
  obtain ⟨N,C,_hC,hr⟩ := actual_physical_qnm_zeros ell hell
  refine ⟨N,?_⟩
  intro n hn
  exact ⟨by simpa only [kPole,←mul_assoc,neg_mul,I_mul_I,neg_neg,one_mul] using (hr n hn).wronskian_zero,
    known_selected_same_index_outside ell hell n⟩


theorem actual_no_depth_nonzero_claim_false (ell : ℕ) (hell : 2≤ell) :
    ¬∃N : ℕ,∀n : ℕ,N≤n → ContinuedUP.fullW .axial ell hell 1 (-I*kPole ell hell n)≠0 := by
  rintro ⟨N,hN⟩
  obtain ⟨M,hM⟩ := actual_without_depth_includes_physical_zeros ell hell
  exact (hN (max N M) (le_max_left _ _)) (hM (max N M) (le_max_right _ _)).1

theorem known_inclusive_same_index_false (ell : ℕ) (hell : 2≤ell) (n : ℕ) :
    ¬(‖kPole ell hell n‖<goodRadius n ↔ n≤n) := by
  intro h
  exact (not_lt_of_ge (known_selected_same_index_outside ell hell n)) (h.mpr le_rfl)

end RWZ.FullOuterCorner
