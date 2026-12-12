import RWZ.SpectralContourCompletionTailLimit
import RWZ.SpectralContourCompletionFullCircleResidue

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement PhysicalQNMZeros PhysicalQNM
open scoped Topology Interval BigOperators ComplexConjugate

/-- The SAME physical inverse derived from the NEW actual circular finite
Cauchy data, explicit vanishing origin/refinement correction, and stable
finite ordinary prefix and the SPECIFIED actual both-bank QNM paired
series. All source normalizations, exhaustive high zeros, finite set
partition, prefix stability and joint contour limits are derived. The
genuine AS term occurs separately once; low multiple poles are retained.
No desired matching, pole simplicity, source-W or convergence premise. -/
theorem actual_full_circular_QNM_spectral_identity (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (c : ℝ) (hc : 0<c) (T X Y : ℝ) (hX : X≠0) (hY : Y≠0) (hT : |X|+|Y|<T) :
    ∃ (N : ℕ) (P0 : ContourPlan ell hell c) (C : ℝ),0<C ∧
      (∀n : ℕ,N≤n → PhysicalRootFacts ell hell n C) ∧ P0.R=goodRadius N ∧
      Summable (fun j : ℕ=>‖actualQNMPairedTerm p ell hell (N+j) X Y T‖) ∧
      RetardedInverseTime.timeKernel p ell hell X Y T=
        actualOrdinarySpectralSum P0 p T X Y+
        (∑'j : ℕ,actualQNMPairedTerm p ell hell (N+j) X Y T)+
        actualASSpectralTerm p ell T X Y+
        ∫v in Ioi (0:ℝ),NIAHighFrequency.rawTimeDensity p ell hell v X Y T := by
  obtain ⟨N,P0,C,hC,hroots,hR0,_he0,hfinite⟩ := actual_finite_prefix_data ell hell c hc
  obtain ⟨Ns,P,hP,heps,hlimit⟩ := actual_full_circular_residue_sequence p ell hell c hc T X Y hX hY hT
  have hindices : Tendsto (fun n : ℕ=>Ns+n) atTop atTop := by
    simpa only [Nat.add_comm] using Filter.tendsto_add_atTop_nat Ns
  have htail := (actual_physical_pair_Ico_limit p ell hell hX hY hT N).comp hindices
  have hpairlimit := htail.const_add (actualOrdinarySpectralSum P0 p T X Y)
  have hsame : ∀ᶠn : ℕ in atTop,
      actualOrdinarySpectralSum P0 p T X Y+
        (∑j∈Finset.Ico N (Ns+n),actualQNMPairedTerm p ell hell j X Y T)=
      actualOrdinarySpectralSum (P n) p T X Y := by
    filter_upwards [hindices.eventually_ge_atTop N,
      heps.eventually (eventually_lt_nhds P0.ε_pos)] with n hn he
    exact (hfinite (Ns+n) hn (P n) (hP n) he.le p T X Y).symm
  have hmatched := hpairlimit.congr' hsame
  have heq := tendsto_nhds_unique hlimit hmatched
  refine ⟨N,P0,C,hC,hroots,hR0,actual_physical_pair_tail_summable p ell hell hX hY hT N,?_⟩
  linear_combination heq

end RWZ.SpectralContourCompletion
