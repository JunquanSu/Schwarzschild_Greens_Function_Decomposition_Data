import RWZ.PhysicalQNMPairedOutside
import RWZ.PhysicalQNMPairedAllOutside
import RWZ.PhysicalQNMPairedPhysical
import RWZ.PhysicalQNMPairedExceptions

/-! Actual paired QNM sums for nonzero finite spatial points. Strict inside is unconditional; strict
outside is proved with an explicit nonzero sine phase. Exceptional strict
outside times remain OPEN and are not silently excluded from the user's
full acceptance target. Equality is intentionally not treated here. -/
namespace RWZ.PhysicalQNMPaired
open Set Filter Metric MeasureTheory GreenKernel PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology ComplexConjugate

theorem actual_right_strict_inside (ell : ℕ) (hell : 2 ≤ ell) {X Y T : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hT : X+Y < T) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (∀ j : ℕ, ActualPairFacts ell hell (N+j) X Y) ∧
      Summable (fun j => ‖pairedTail ell hell N X Y T j‖) ∧
      Tendsto (pairedPartialSum ell hell N X Y T) atTop
        (𝓝 (∑' j, pairedTail ell hell N X Y T j)) := by
  obtain ⟨N0,hb⟩ := actual_physical_tail ell hell X Y
  exact ⟨N0,fun N hN => ⟨hb N hN,actual_paired_strict_inside ell hell hX hY hT N,
    actual_paired_strict_inside_ordered ell hell hX hY hT N⟩⟩

/-- Actual ordinary divergence in the proved strict-outside subdomain.
The phase guard is indispensable with the available physical first-order
upper bounds and is retained visibly in this public type. -/
theorem actual_right_strict_outside_noncancelling (ell : ℕ) (hell : 2 ≤ ell) {X Y T : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hT : T < X+Y)
    (hphase : Real.sin (height*(T-X-Y)) ≠ 0) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (∀ j : ℕ, ActualPairFacts ell hell (N+j) X Y) ∧
      ¬ ∃ L : ℂ, Tendsto (pairedPartialSum ell hell N X Y T) atTop (𝓝 L) := by
  obtain ⟨N0,hb⟩ := actual_physical_tail ell hell X Y
  exact ⟨N0,fun N hN => ⟨hb N hN,actual_paired_strict_outside ell hell hX hY hT hphase N⟩⟩

/-- All six strict spatial orderings with X,Y nonzero. The actual simple
poles and both-bank s/k residues are part of the accepted high tail. -/
theorem actual_nonzero_strict_inside (ell : ℕ) (hell : 2 ≤ ell) {X Y T : ℝ}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hT : |X|+|Y| < T) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (∀ j : ℕ, ActualPairFacts ell hell (N+j) X Y) ∧
      Summable (fun j => ‖pairedTail ell hell N X Y T j‖) ∧
      Tendsto (pairedPartialSum ell hell N X Y T) atTop
        (𝓝 (∑' j, pairedTail ell hell N X Y T j)) := by
  obtain ⟨N0,hb⟩ := actual_physical_tail ell hell X Y
  exact ⟨N0,fun N hN => ⟨hb N hN,actual_all_paired_strict_inside ell hell hX hY hT N,
    actual_all_paired_strict_inside_ordered ell hell hX hY hT N⟩⟩

/-- The phase condition is explicit: no all-time outside claim is made
from the available leading error. Equality is outside this packet. -/
theorem actual_nonzero_strict_outside_noncancelling (ell : ℕ) (hell : 2 ≤ ell) {X Y T : ℝ}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hT : T < |X|+|Y|)
    (hphase : Real.sin (height*(T-(|X|+|Y|))) ≠ 0) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (∀ j : ℕ, ActualPairFacts ell hell (N+j) X Y) ∧
      ¬ ∃ L : ℂ, Tendsto (pairedPartialSum ell hell N X Y T) atTop (𝓝 L) := by
  obtain ⟨N0,hb⟩ := actual_physical_tail ell hell X Y
  exact ⟨N0,fun N hN => ⟨hb N hN,actual_all_paired_strict_outside ell hell hX hY hT hphase N⟩⟩

theorem all_exceptional_time_iff (X Y T : ℝ) :
    Real.sin (height*(T-(|X|+|Y|)))=0 ↔
      ∃ m : ℤ, T=|X|+|Y|+(m:ℝ)*Real.pi/height := by
  simpa only [sub_add_eq_sub_sub] using exceptional_time_iff |X| |Y| T

end RWZ.PhysicalQNMPaired
