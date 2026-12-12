import RWZ.PhysicalContourRadiiSets

namespace RWZ.PhysicalContourRadii
open Set Filter Metric Complex Real
open scoped Topology

/-- In ANY nonempty real interval there is an actual admissible level,
even after finitely many previous grid choices have been removed. -/
theorem actual_good_between (ell : ℕ) (hell : 2≤ell) {a b : ℝ} (hab : a<b)
    (used : Finset ℝ) : ∃ x ∈ Ioo a b,x ∉ badLevels ell hell ∧ x∉used := by
  have hc := (actual_bad_levels_countable ell hell).union used.finite_toSet.countable
  obtain ⟨x,hx,hxab⟩ := (hc.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hab)
  exact ⟨x,hxab,fun h => hx (Or.inl h),fun h => hx (Or.inr h)⟩

/-- Explicit coordinate consequences of the actual chosen set.
This is only equality avoidance, not a uniform lower bound or clearance. -/
theorem actual_good_properties (ell : ℕ) (hell : 2≤ell) {x : ℝ}
    (hx : x∉badLevels ell hell) : x≠0 ∧ ∀ z ∈ allPossible ell hell,
      z.re≠x ∧ z.im≠x ∧ |z.re|≠x ∧ |z.im|≠x := by
  refine ⟨?_,?_⟩
  · intro h0
    apply hx
    exact Or.inr (by simpa only [mem_singleton_iff] using h0)
  · intro z hz
    refine ⟨?_,?_,?_,?_⟩
    · intro he; exact hx (Or.inl (Or.inl (Or.inl (Or.inl ⟨z,hz,he⟩))))
    · intro he; exact hx (Or.inl (Or.inl (Or.inl (Or.inr ⟨z,hz,he⟩))))
    · intro he; exact hx (Or.inl (Or.inl (Or.inr ⟨z,hz,he⟩)))
    · intro he; exact hx (Or.inl (Or.inr ⟨z,hz,he⟩))

/-- Arbitrarily large physical truncations can be chosen without an
actual pole on any positive/negative R Cartesian coordinate line. -/
theorem actual_large_radius (ell : ℕ) (hell : 2≤ell) (M : ℝ) :
    ∃ R : ℝ,0<R ∧ M<R ∧ R<max M 0+1 ∧ R∉badLevels ell hell := by
  obtain ⟨R,hR,hbad,_⟩ := actual_good_between ell hell
    (show max M 0<max M 0+1 by linarith) ∅
  exact ⟨R,(le_max_right M 0).trans_lt hR.1,(le_max_left M 0).trans_lt hR.1,hR.2,hbad⟩

theorem actual_small_radius (ell : ℕ) (hell : 2≤ell) {δ : ℝ} (hδ : 0<δ) :
    ∃ ε : ℝ,0<ε ∧ ε<δ ∧ ε∉badLevels ell hell := by
  obtain ⟨ε,hε,hbad,_⟩ := actual_good_between ell hell hδ ∅
  exact ⟨ε,hε.1,hε.2,hbad⟩

end RWZ.PhysicalContourRadii
