import RWZ.NonLatticeCutPoleBase

namespace RWZ.NonLatticeCutPole
open Set Filter Complex ExteriorJost
open scoped Topology

theorem actual_expansion_dictionary (p : Parity) (ell : ℕ) (hell : 2≤ell) :
    horizonUpperModesExpansion p ell hell=horizonArcExpansion p ell hell := by
  cases p <;> rfl

/-- Actual source H is nontrivial for EVERY nonresonant frequency, also
negative real frequencies. This uses the actual convergent Frobenius unit,
not a UHP-only uniqueness or potential-mass cutoff. -/
theorem actual_incoming_nontrivial (p : Parity) (ell : ℕ) (hell : 2≤ell)
    (s : ℂ) (hs : HorizonNonresonant s) :
    ∃X : ℝ,(ContinuedUP.incoming p ell hell s).value X≠0 := by
  let d := horizonArcExpansion p ell hell
  have hu := physical_frobenius_horizon_unit d.w s d.C_pos d.R_pos d.bound
  obtain ⟨X,hq,hX⟩ := ((hu.eventually_ne (by norm_num : (1:ℂ)≠0)).and
    (eventually_lt_atBot (0:ℝ))).exists
  have hn : physicalFrobeniusHorizon d.w s (X:ℂ)≠0 := by
    intro hz
    exact hq (by rw [hz,zero_div])
  refine ⟨X,?_⟩
  change canonicalHorizon (horizonUpperModesExpansion p ell hell) s X≠0
  rw [actual_expansion_dictionary,horizon_arc_physical_series p ell hell s hs X hX]
  exact hn

/-- Actual ordinary W-zero test implies the actual reflection coefficient
is NONZERO. Both incidences cannot vanish because actual H is nontrivial.
The W-zero TEST is eliminated only by the final physical contradiction. -/
theorem actual_Aref_nonzero_of_W_zero (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {v : ℝ} (hv : 0<v) (hn : NonLattice v) {σ : ℝ} (hσ : σ=1 ∨ σ= -1)
    (hW : ContinuedUP.fullW p ell hell σ (frequency v)=0) :
    PhysicalIncidence.Aref p ell hell σ (frequency v)≠0 := by
  have hs := actual_frequency_nonzero hv
  have hd : 0≤(damping (frequency v) σ).re := by simp [frequency,damping,speed,Complex.mul_re]
  have hi := (PhysicalIncidence.Ainc_zero_iff_fullW_zero p ell hell σ hs).mpr hW
  obtain ⟨X,hX⟩ := actual_incoming_nontrivial p ell hell (frequency v) (actual_horizon_nonresonant hn)
  have hr := (PhysicalIncidence.connection_rows p ell hell hσ hs hd X).1
  intro hz
  rw [hi,hz,zero_mul,zero_mul,zero_add] at hr
  exact hX hr

theorem actual_source_rows_of_W_zero (p : Parity) (ell : ℕ) (hell : 2≤ell)
    {v : ℝ} (hv : 0<v) {σ : ℝ} (hσ : σ=1 ∨ σ= -1)
    (hW : ContinuedUP.fullW p ell hell σ (frequency v)=0) (X : ℝ) :
    (ContinuedUP.incoming p ell hell (frequency v)).value X=
      PhysicalIncidence.Aref p ell hell σ (frequency v)*ContinuedUP.value p ell σ (frequency v) X ∧
    deriv (ContinuedUP.incoming p ell hell (frequency v)).value X=
      PhysicalIncidence.Aref p ell hell σ (frequency v)*ContinuedUP.first p ell σ (frequency v) X := by
  have hs := actual_frequency_nonzero hv
  have hd : 0≤(damping (frequency v) σ).re := by simp [frequency,damping,speed,Complex.mul_re]
  have hi := (PhysicalIncidence.Ainc_zero_iff_fullW_zero p ell hell σ hs).mpr hW
  have hr := PhysicalIncidence.connection_rows p ell hell hσ hs hd X
  simpa only [hi,zero_mul,zero_add] using hr

end RWZ.NonLatticeCutPole
