import RWZ.HorizonCutCancellationPole

namespace RWZ.HorizonCutCancellation
open Complex Filter
open scoped Topology

/-- Actual finite-lattice Green-pole classification by the remaining
physical companion/UP incidence,for the FAMILY of spatial kernels.
The two sides are derived from actual functions. This equivalence does
not prove that the reduced W is nonzero at all non-AS lattice points. -/
theorem actual_nonAS_cut_pole_iff (p : Parity) (ell : ℕ) (hell : 2≤ell) {σ : ℝ}
    (hσ : σ=1 ∨ σ= -1) (N : ℕ) (hN : 0<N) (hne : N≠removableASIndex ell) :
    FrequencyContourMeromorphic.IsCutPole p ell hell σ ((N:ℝ)/2) ↔ reducedW p ell hell σ N=0 := by
  constructor
  · rintro ⟨X,Y,hm,hord⟩
    by_contra hW
    obtain ⟨ha,heq⟩ := actual_nonAS_kernel_extension p ell hell hσ N hN hne hW X Y
    have hlim : ∃ a : ℂ,Tendsto (fun s => FrequencyContourMeromorphic.germGreen p ell hell σ s X Y)
        (𝓝[≠] (latticePoint N)) (𝓝 a) := by
      refine ⟨clearedKernel p ell hell σ N (latticePoint N) X Y,?_⟩
      exact (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq
    rw [lattice_real_coordinate] at hlim
    exact (not_lt_of_ge (hm.tendsto_nhds_iff_order_nonneg.mp hlim)) hord
  · intro hzero
    obtain ⟨X,Y,hno⟩ := actual_zero_incidence_no_finite_limit p ell hell hσ N hN hne hzero
    have hm := FrequencyContourMeromorphic.actual_green_germ_meromorphic p ell hell hσ
      (show (0:ℝ)<(N:ℝ)/2 by positivity) X Y
    refine ⟨X,Y,hm,?_⟩
    apply lt_of_not_ge
    intro hn
    apply hno
    rw [lattice_real_coordinate]
    exact hm.tendsto_nhds_of_order_nonneg hn

end RWZ.HorizonCutCancellation
