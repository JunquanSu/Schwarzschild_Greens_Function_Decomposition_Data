import RWZ.PolarQNMPairedPhysical
import RWZ.PolarQNMPairedLate
import RWZ.PolarQNMPairedEarly
import RWZ.PolarQNMPairedStability

/-! Actual polar paired QNM sums on their proved high physical tail.
Exceptional strictly earlier phases remain OPEN. Equality is deferred. -/
namespace RWZ.PolarQNMPaired
open Set Filter Metric PhysicalQNM PhysicalQNMZeros
open scoped Topology ComplexConjugate

theorem actual_nonzero_strict_late (ell : ℕ) (hell : 2≤ell) {X Y T : ℝ}
    (hX : X≠0) (hY : Y≠0) (hT : |X|+|Y|<T) :
    ∃N0 : ℕ,∀N : ℕ,N0≤N →
      (∀j : ℕ,ActualPolarPairFacts ell hell (N+j) X Y) ∧
      Summable (fun j=>‖pairedTail ell hell N X Y T j‖) ∧
      Tendsto (pairedPartialSum ell hell N X Y T) atTop (𝓝 (∑'j,pairedTail ell hell N X Y T j)) := by
  obtain ⟨N0,hb⟩ := actual_physical_tail ell hell X Y
  exact ⟨N0,fun N hN=>⟨hb N hN,actual_paired_strict_late ell hell hX hY hT N,
    actual_paired_strict_late_ordered ell hell hX hY hT N⟩⟩

theorem actual_nonzero_strict_early_noncancelling (ell : ℕ) (hell : 2≤ell) {X Y T : ℝ}
    (hX : X≠0) (hY : Y≠0) (hT : T < |X|+|Y|)
    (hphase : Real.sin (height*(T-(|X|+|Y|)))≠0) :
    ∃N0 : ℕ,∀N : ℕ,N0≤N →
      (∀j : ℕ,ActualPolarPairFacts ell hell (N+j) X Y) ∧
      ¬∃L : ℂ,Tendsto (pairedPartialSum ell hell N X Y T) atTop (𝓝 L) := by
  obtain ⟨N0,hb⟩ := actual_physical_tail ell hell X Y
  exact ⟨N0,fun N hN=>⟨hb N hN,actual_paired_strict_early ell hell hX hY hT hphase N⟩⟩

theorem exceptional_time_iff (X Y T : ℝ) :
    Real.sin (height*(T-(|X|+|Y|)))=0 ↔∃m : ℤ,T=|X|+|Y|+(m:ℝ)*Real.pi/height :=
  PhysicalQNMPaired.all_exceptional_time_iff X Y T

end RWZ.PolarQNMPaired
