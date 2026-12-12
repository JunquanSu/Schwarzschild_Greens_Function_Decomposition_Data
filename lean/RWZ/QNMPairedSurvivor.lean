import RWZ.QNMPairedSurvivorExceptional

/-! Actual selected high-tail paired QNM classification, RW and Z,
ALL fixed nonzero spatial positions, STRICT times. Equality is deferred.
Exceptional strictly earlier phases are proved by the actual first
survivor, not removed by a phase guard or an assumed physical expansion. -/
namespace RWZ.QNMPairedSurvivor
open Real Complex Set Filter Metric PhysicalQNM PhysicalQNMZeros
open scoped Topology ComplexConjugate

theorem actual_rw_early_term_lower (ell : ℕ) (hell : 2≤ell) {X Y T : ℝ}
    (hX : X≠0) (hY : Y≠0) (hT : T < |X|+|Y|) :
    ∃N0 : ℕ,∃c : ℝ,0<c ∧∀n : ℕ,N0≤n →
      c≤‖PhysicalQNMPaired.pairedMode ell hell n X Y T‖ := by
  by_cases hs : Real.sin (height*(T-(|X|+|Y|)))=0
  · exact actual_exceptional_term_lower ell hell hX hY hT hs
  · exact PhysicalQNMPaired.actual_all_outside_pair_lower ell hell hX hY hT hs

theorem actual_z_early_term_lower (ell : ℕ) (hell : 2≤ell) {X Y T : ℝ}
    (hX : X≠0) (hY : Y≠0) (hT : T < |X|+|Y|) :
    ∃N0 : ℕ,∃c : ℝ,0<c ∧∀n : ℕ,N0≤n →
      c≤‖PolarQNMPaired.pairedMode ell hell n X Y T‖ := by
  by_cases hs : Real.sin (height*(T-(|X|+|Y|)))=0
  · exact actual_polar_exceptional_term_lower ell hell hX hY hT hs
  · exact PolarQNMPaired.actual_early_pair_lower ell hell hX hY hT hs

theorem actual_rw_early_term_test (ell : ℕ) (hell : 2≤ell) {X Y T : ℝ}
    (hX : X≠0) (hY : Y≠0) (hT : T < |X|+|Y|) (N : ℕ) :
    ¬Tendsto (PhysicalQNMPaired.pairedTail ell hell N X Y T) atTop (𝓝 0) := by
  obtain ⟨N0,c,hc,hb⟩ := actual_rw_early_term_lower ell hell hX hY hT
  intro ht
  have hsmall := ht.norm.eventually (gt_mem_nhds (by simpa only [norm_zero] using hc))
  have hlarge : ∀ᶠ j : ℕ in atTop,c≤‖PhysicalQNMPaired.pairedTail ell hell N X Y T j‖ := by
    filter_upwards [eventually_ge_atTop N0] with j hj
    exact hb (N+j) (by omega)
  obtain ⟨j,hj,hj'⟩ := (hsmall.and hlarge).exists
  exact (not_lt_of_ge hj') hj

theorem actual_z_early_term_test (ell : ℕ) (hell : 2≤ell) {X Y T : ℝ}
    (hX : X≠0) (hY : Y≠0) (hT : T < |X|+|Y|) (N : ℕ) :
    ¬Tendsto (PolarQNMPaired.pairedTail ell hell N X Y T) atTop (𝓝 0) := by
  obtain ⟨N0,c,hc,hb⟩ := actual_z_early_term_lower ell hell hX hY hT
  intro ht
  have hsmall := ht.norm.eventually (gt_mem_nhds (by simpa only [norm_zero] using hc))
  have hlarge : ∀ᶠ j : ℕ in atTop,c≤‖PolarQNMPaired.pairedTail ell hell N X Y T j‖ := by
    filter_upwards [eventually_ge_atTop N0] with j hj
    exact hb (N+j) (by omega)
  obtain ⟨j,hj,hj'⟩ := (hsmall.and hlarge).exists
  exact (not_lt_of_ge hj') hj

theorem actual_rw_strict_early (ell : ℕ) (hell : 2≤ell) {X Y T : ℝ}
    (hX : X≠0) (hY : Y≠0) (hT : T < |X|+|Y|) (N : ℕ) :
    ¬∃L : ℂ,Tendsto (PhysicalQNMPaired.pairedPartialSum ell hell N X Y T) atTop (𝓝 L) := by
  rintro ⟨L,hL⟩
  exact actual_rw_early_term_test ell hell hX hY hT N (horizon_modes_ordered_term_test hL)

theorem actual_z_strict_early (ell : ℕ) (hell : 2≤ell) {X Y T : ℝ}
    (hX : X≠0) (hY : Y≠0) (hT : T < |X|+|Y|) (N : ℕ) :
    ¬∃L : ℂ,Tendsto (PolarQNMPaired.pairedPartialSum ell hell N X Y T) atTop (𝓝 L) := by
  rintro ⟨L,hL⟩
  exact actual_z_early_term_test ell hell hX hY hT N (horizon_modes_ordered_term_test hL)

/-- Actual both-bank roots, source+1 s/k residues and clockwise time
orientation on the SAME high tail, together with ordinary divergence at
EVERY strict earlier time, including all earlier phase zeros. -/
theorem actual_rw_nonzero_strict_early (ell : ℕ) (hell : 2≤ell) {X Y T : ℝ}
    (hX : X≠0) (hY : Y≠0) (hT : T < |X|+|Y|) :
    ∃N0 : ℕ,∀N : ℕ,N0≤N →
      (∀j : ℕ,PhysicalQNMPaired.ActualPairFacts ell hell (N+j) X Y) ∧
      ¬∃L : ℂ,Tendsto (PhysicalQNMPaired.pairedPartialSum ell hell N X Y T) atTop (𝓝 L) := by
  obtain ⟨N0,hb⟩ := PhysicalQNMPaired.actual_physical_tail ell hell X Y
  exact ⟨N0,fun N hN=>⟨hb N hN,actual_rw_strict_early ell hell hX hY hT N⟩⟩

theorem actual_z_nonzero_strict_early (ell : ℕ) (hell : 2≤ell) {X Y T : ℝ}
    (hX : X≠0) (hY : Y≠0) (hT : T < |X|+|Y|) :
    ∃N0 : ℕ,∀N : ℕ,N0≤N →
      (∀j : ℕ,PolarQNMPaired.ActualPolarPairFacts ell hell (N+j) X Y) ∧
      ¬∃L : ℂ,Tendsto (PolarQNMPaired.pairedPartialSum ell hell N X Y T) atTop (𝓝 L) := by
  obtain ⟨N0,hb⟩ := PolarQNMPaired.actual_physical_tail ell hell X Y
  exact ⟨N0,fun N hN=>⟨hb N hN,actual_z_strict_early ell hell hX hY hT N⟩⟩

theorem actual_rw_nonzero_strict_late (ell : ℕ) (hell : 2≤ell) {X Y T : ℝ}
    (hX : X≠0) (hY : Y≠0) (hT : |X|+|Y|<T) :
    ∃N0 : ℕ,∀N : ℕ,N0≤N →
      (∀j : ℕ,PhysicalQNMPaired.ActualPairFacts ell hell (N+j) X Y) ∧
      Summable (fun j=>‖PhysicalQNMPaired.pairedTail ell hell N X Y T j‖) ∧
      Tendsto (PhysicalQNMPaired.pairedPartialSum ell hell N X Y T) atTop
        (𝓝 (∑'j,PhysicalQNMPaired.pairedTail ell hell N X Y T j)) :=
  PhysicalQNMPaired.actual_nonzero_strict_inside ell hell hX hY hT

theorem actual_z_nonzero_strict_late (ell : ℕ) (hell : 2≤ell) {X Y T : ℝ}
    (hX : X≠0) (hY : Y≠0) (hT : |X|+|Y|<T) :
    ∃N0 : ℕ,∀N : ℕ,N0≤N →
      (∀j : ℕ,PolarQNMPaired.ActualPolarPairFacts ell hell (N+j) X Y) ∧
      Summable (fun j=>‖PolarQNMPaired.pairedTail ell hell N X Y T j‖) ∧
      Tendsto (PolarQNMPaired.pairedPartialSum ell hell N X Y T) atTop
        (𝓝 (∑'j,PolarQNMPaired.pairedTail ell hell N X Y T j)) :=
  PolarQNMPaired.actual_nonzero_strict_late ell hell hX hY hT

end RWZ.QNMPairedSurvivor
