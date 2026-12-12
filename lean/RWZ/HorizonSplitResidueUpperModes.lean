import RWZ.HorizonSplitResidueUpperModesResidue

namespace RWZ
open Set Filter MeasureTheory Finset
open scoped Topology
set_option maxHeartbeats 1000000

theorem horizon_upper_modes_term_eq_shifted (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (n : ℕ) (X Y T : ℝ) :
    horizonUpperModesTerm p ell hell n X Y T =
      horizonPhysicalMode p ell ((n+(horizonUpperModesStart (physicalPotential p ell)-1))+1) X Y 1 T := by
  rw [horizon_upper_modes_term_eq_canonical]
  unfold horizonUpperModesIndex
  have h := horizon_upper_modes_start_pos (physicalPotential p ell)
  congr 1
  omega

/-- Removing a finite canonical prefix preserves natural-order convergence;
this lemma never identifies that prefix with physical Green residues. -/
theorem horizon_upper_modes_ordered_suffix (f : ℕ → ℂ) (K : ℕ) (l : ℂ)
    (hl : Tendsto (fun n => ∑ j ∈ range n, f j) atTop (𝓝 l)) :
    Tendsto (fun n => ∑ j ∈ range n, f (j+K)) atTop (𝓝 (l-∑ j ∈ range K, f j)) := by
  have h : Tendsto (fun n => (∑ j ∈ range (n+K), f j)-∑ j ∈ range K, f j)
      atTop (𝓝 (l-∑ j ∈ range K, f j)) :=
    (hl.comp (tendsto_add_atTop_nat K)).sub_const _
  apply h.congr'
  exact Eventually.of_forall (fun n => by
    change (∑ j ∈ range (n+K), f j)-(∑ j ∈ range K, f j) = ∑ j ∈ range n, f (j+K)
    rw [Nat.add_comm n K,Finset.sum_range_add,add_sub_cancel_left]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.add_comm K j])

/-- Genuine absolute convergence of actual PIA reflected-residue terms on
the deterministic high-mode suffix. All finite real X,Y are allowed. -/
theorem horizon_upper_modes_strict (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y T : ℝ) (hT : T < -(X+Y)) :
    Summable (fun n => ‖horizonUpperModesTerm p ell hell n X Y T‖) := by
  have h := (summable_nat_add_iff (horizonUpperModesStart (physicalPotential p ell)-1)).mpr
    (horizon_physical_upper_strict p ell hell X Y T hT)
  simpa only [←horizon_upper_modes_term_eq_shifted p ell hell] using h

theorem horizon_upper_modes_strict_ordered (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y T : ℝ) (hT : T < -(X+Y)) :
    Tendsto (fun n => ∑ j ∈ range n, horizonUpperModesTerm p ell hell j X Y T)
      atTop (𝓝 (∑' j, horizonUpperModesTerm p ell hell j X Y T)) :=
  (summable_norm_iff.mp (horizon_upper_modes_strict p ell hell X Y T hT)).hasSum.tendsto_sum_nat

/-- At equality, the actual suffix has the canonical ordered limit minus a
finite CANONICAL reference prefix. No physical low-N Neumann value is used. -/
theorem horizon_upper_modes_endpoint_limit_eq_canonical (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y : ℝ) : ∃ l : ℂ,
    Tendsto (fun n => ∑ j ∈ range n, horizonPhysicalMode p ell (j+1) X Y 1 (-(X+Y))) atTop (𝓝 l) ∧
    Tendsto (fun n => ∑ j ∈ range n, horizonUpperModesTerm p ell hell j X Y (-(X+Y))) atTop
      (𝓝 (l-∑ j ∈ range (horizonUpperModesStart (physicalPotential p ell)-1),
        horizonPhysicalMode p ell (j+1) X Y 1 (-(X+Y)))) := by
  obtain ⟨l,hl⟩ := (horizon_physical_upper_endpoint p ell hell X Y).2.1
  refine ⟨l,hl,?_⟩
  have h := horizon_upper_modes_ordered_suffix
    (fun j => horizonPhysicalMode p ell (j+1) X Y 1 (-(X+Y)))
    (horizonUpperModesStart (physicalPotential p ell)-1) l hl
  simpa only [←horizon_upper_modes_term_eq_shifted p ell hell] using h

theorem horizon_upper_modes_endpoint_not_absolute (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y : ℝ) : ¬Summable (fun n => ‖horizonUpperModesTerm p ell hell n X Y (-(X+Y))‖) := by
  intro h
  have hs : Summable (fun n =>
      ‖horizonPhysicalMode p ell ((n+(horizonUpperModesStart (physicalPotential p ell)-1))+1) X Y 1 (-(X+Y))‖) := by
    simpa only [horizon_upper_modes_term_eq_shifted] using h
  exact (horizon_physical_upper_endpoint p ell hell X Y).2.2
    ((summable_nat_add_iff (horizonUpperModesStart (physicalPotential p ell)-1)).mp hs)

theorem horizon_upper_modes_endpoint (p : Parity) (ell : ℕ) (hell : 2 ≤ ell) (X Y : ℝ) :
    (∃ l : ℂ, Tendsto (fun n => ∑ j ∈ range n, horizonUpperModesTerm p ell hell j X Y (-(X+Y))) atTop (𝓝 l)) ∧
    ¬Summable (fun n => ‖horizonUpperModesTerm p ell hell n X Y (-(X+Y))‖) := by
  obtain ⟨l,_,hl⟩ := horizon_upper_modes_endpoint_limit_eq_canonical p ell hell X Y
  exact ⟨⟨_,hl⟩,horizon_upper_modes_endpoint_not_absolute p ell hell X Y⟩

theorem horizon_upper_modes_fail_term_test (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y T : ℝ) (hT : -(X+Y) < T) :
    ¬Tendsto (fun n => horizonUpperModesTerm p ell hell n X Y T) atTop (𝓝 0) := by
  intro h
  have hs : Tendsto (fun n =>
      horizonPhysicalMode p ell ((n+(horizonUpperModesStart (physicalPotential p ell)-1))+1) X Y 1 T) atTop (𝓝 0) := by
    simpa only [horizon_upper_modes_term_eq_shifted] using h
  exact (horizon_physical_upper_exterior p ell hell X Y T hT).1
    ((tendsto_add_atTop_iff_nat (horizonUpperModesStart (physicalPotential p ell)-1)).mp hs)

theorem horizon_upper_modes_exterior_diverge (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    (X Y T : ℝ) (hT : -(X+Y) < T) :
    ¬∃ l : ℂ, Tendsto (fun n => ∑ j ∈ range n, horizonUpperModesTerm p ell hell j X Y T) atTop (𝓝 l) := by
  rintro ⟨l,hl⟩
  exact horizon_upper_modes_fail_term_test p ell hell X Y T hT (horizon_modes_ordered_term_test hl)

end RWZ
