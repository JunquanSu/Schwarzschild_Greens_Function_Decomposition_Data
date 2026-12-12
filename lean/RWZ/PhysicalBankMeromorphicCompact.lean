import RWZ.PhysicalBankMeromorphicAnalytic

namespace RWZ.PhysicalBankMeromorphic
open Set Filter Metric ExteriorJost
open scoped Topology

/-- On any compact set contained in a genuine strict bank there are
only finitely many actual full-W zeros. These are possible singularities;
no pole is asserted at a cancelled numerator or at every denominator zero. -/
theorem actual_compact_fullW_zeros_finite (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {σ : ℝ} (hσ : σ=1 ∨ σ= -1) {K : Set ℂ} (hK : IsCompact K)
    (hKB : K ⊆ rayDampingDomain σ) :
    {s ∈ K | ContinuedUP.fullW p ell hell σ s=0}.Finite := by
  classical
  have hloc : ∀ z : K,∃ δ : ℝ,0<δ ∧
      ∀ s ∈ ball (z:ℂ) δ,ContinuedUP.fullW p ell hell σ s=0 → s=z := by
    intro z
    obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhdsWithin_iff.mp
      (actual_fullW_isolated p ell hell hσ (hKB z.property))
    refine ⟨δ,hδ,?_⟩
    intro s hs hWs
    by_contra hne
    exact (hb ⟨hs,by simpa only [mem_compl_iff,mem_singleton_iff] using hne⟩) hWs
  choose δ hδ hu using hloc
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover (fun z : K => ball (z:ℂ) (δ z))
    (fun _ => isOpen_ball) (by
      intro z hz
      exact mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hδ ⟨z,hz⟩)⟩)
  refine (t.finite_toSet.image (fun z : K => (z:ℂ))).subset ?_
  intro s hs
  obtain ⟨z,hzt,hzs⟩ := mem_iUnion₂.mp (ht hs.1)
  exact ⟨z,hzt,(hu z s hzs hs.2).symm⟩

end RWZ.PhysicalBankMeromorphic
