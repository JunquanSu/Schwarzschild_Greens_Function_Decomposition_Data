import RWZ.SpectralContourCompletionLeftOuter
import RWZ.HorizonPhysicalModes

namespace RWZ.SpectralContourCompletion
open Real Complex Set Filter MeasureTheory Finset
open scoped Topology Interval BigOperators

theorem left_Icc_successor_limit (f : ℕ→ℂ) (hf : Summable (fun n : ℕ=>f (n+1))) :
    Tendsto (fun m : ℕ=>∑N∈Finset.Icc 1 m,f N) atTop (𝓝 (∑'n : ℕ,f (n+1))) := by
  apply hf.hasSum.tendsto_sum_nat.congr'
  apply Eventually.of_forall
  intro m
  change (∑i∈Finset.range m,f (i+1))=(∑N∈Finset.Icc 1 m,f N)
  rw [←Nat.Ico_succ_right,Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Nat.add_comm 1 n]

theorem actual_left_mode_limits (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (T X Y : ℝ) (hlo : X+Y<T) (hup : T < -(X+Y)) :
    Summable (fun n : ℕ=>‖horizonPhysicalMode p ell (n+1) X Y (-1) T‖) ∧
    Summable (fun n : ℕ=>‖horizonPhysicalMode p ell (n+1) X Y 1 T‖) ∧
    Tendsto (fun m : ℕ=>∑N∈Finset.Icc 1 m,horizonPhysicalMode p ell N X Y (-1) T) atTop
      (𝓝 (∑'n : ℕ,horizonPhysicalMode p ell (n+1) X Y (-1) T)) ∧
    Tendsto (fun m : ℕ=>∑N∈Finset.Icc 1 m,horizonPhysicalMode p ell N X Y 1 T) atTop
      (𝓝 (∑'n : ℕ,horizonPhysicalMode p ell (n+1) X Y 1 T)) := by
  have hl := horizon_physical_lower_strict p ell hell X Y T hlo
  have hu := horizon_physical_upper_strict p ell hell X Y T hup
  exact ⟨hl,hu,left_Icc_successor_limit _ (summable_norm_iff.mp hl),
    left_Icc_successor_limit _ (summable_norm_iff.mp hu)⟩

end RWZ.SpectralContourCompletion
