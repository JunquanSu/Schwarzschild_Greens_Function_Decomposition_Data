import RWZ.SpectralContourCompletionPrefixActual
import RWZ.PhysicalQNMPairedAllInside
import RWZ.PolarQNMPairedLate

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter Metric MeasureTheory Finset ActualFiniteSpectralContour SpectralContourRefinement PhysicalQNMZeros PhysicalQNM
open scoped Topology Interval BigOperators ComplexConjugate

theorem actual_physical_pair_tail_summable (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {T X Y : ℝ} (hX : X≠0) (hY : Y≠0) (hT : |X|+|Y|<T) (N : ℕ) :
    Summable (fun j : ℕ=>‖actualQNMPairedTerm p ell hell (N+j) X Y T‖) := by
  cases p with
  | axial => simpa only [actualQNMPairedTerm,PhysicalQNMPaired.pairedTail] using
      PhysicalQNMPaired.actual_all_paired_strict_inside ell hell hX hY hT N
  | polar => simpa only [actualQNMPairedTerm,PolarQNMPaired.pairedTail] using
      PolarQNMPaired.actual_paired_strict_late ell hell hX hY hT N

/-- Exact index conversion from physical ordered pairs to the R_m
finite-contour indexing n in Ico N m; finite default roots never enter. -/
theorem actual_physical_pair_Ico_limit (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {T X Y : ℝ} (hX : X≠0) (hY : Y≠0) (hT : |X|+|Y|<T) (N : ℕ) :
    Tendsto (fun m : ℕ=>∑n∈Finset.Ico N m,actualQNMPairedTerm p ell hell n X Y T)
      atTop (𝓝 (∑'j : ℕ,actualQNMPairedTerm p ell hell (N+j) X Y T)) := by
  have hs := (summable_norm_iff.mp (actual_physical_pair_tail_summable p ell hell hX hY hT N)).hasSum.tendsto_sum_nat
  have ht := hs.comp (Filter.tendsto_sub_atTop_nat N)
  apply ht.congr'
  apply Eventually.of_forall
  intro m
  simp only [Function.comp_apply,Finset.sum_Ico_eq_sum_range]

end RWZ.SpectralContourCompletion
