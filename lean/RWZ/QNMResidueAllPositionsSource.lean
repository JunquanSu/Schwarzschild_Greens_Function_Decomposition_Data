import RWZ.PhysicalQNMExcitation
import RWZ.QNMActualHorizon

namespace RWZ.QNMResidueAllPositions
open Real Complex Set Filter Metric GreenKernel PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology

/-- Existing actual hatted raw state, without changing its construction. -/
noncomputable def H (ell : ℕ) (hell : 2≤ell) (R X : ℝ) (s : ℂ) : RadialState :=
  PhysicalIncidenceProjector.hatState .axial ell hell R X s

/-- At a genuine actual selected zero, BOTH raw rows satisfy Hhat=Bhat*UP.
This is derived from the actual connection, not a residue premise. -/
theorem selected_hatted_connection (ell : ℕ) (hell : 2≤ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) (X : ℝ) :
    H ell hell (realCenter n) X (sPole ell hell n)=
      hatB ell hell (realCenter n) (sPole ell hell n) •
        (ContinuedUP.value .axial ell 1 (sPole ell hell n) X,
          ContinuedUP.first .axial ell 1 (sPole ell hell n) X) := by
  have hg := center_disk_plus_bank n _ hf.mem_disk
  have hs := center_disk_contained n _ hf.mem_disk
  have hc := PhysicalIncidence.connection_rows .axial ell hell (Or.inl rfl)
    hf.frequency_nonzero hg.2.2.1.le X
  rw [hf.incidence_zero,zero_mul,zero_add,zero_mul,zero_add] at hc
  unfold H
  rw [PhysicalIncidenceProjector.hatState_ordinary .axial ell hell width_pos
    hf.projector_admitted hs hg.2.2.2 X]
  rw [hatB_overlap ell hell width_pos hf.projector_admitted hs hg.2.2.2 hg.2.2.1.le]
  rw [PhysicalIncidence.incoming_eq_old_horizon] at hc
  rcases hc with ⟨hcv,hcp⟩
  change canonicalHorizon (horizonArcExpansion .axial ell hell) (sPole ell hell n) X=_ at hcv
  change deriv (canonicalHorizon (horizonArcExpansion .axial ell hell) (sPole ell hell n)) X=_ at hcp
  simp only [Prod.smul_mk,smul_eq_mul]
  apply Prod.ext
  · dsimp only
    rw [hcv]
    ring
  · dsimp only
    rw [hcp]
    ring

/-- The requested all-position source-normalized formula. Bhat nonzero is
an explicit primitive guard here, discharged by the actual rate consumer. -/
theorem selected_residue_dictionary (ell : ℕ) (hell : 2≤ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C)
    (hB : hatB ell hell (realCenter n) (sPole ell hell n)≠0) (X Y : ℝ) :
    residueValue ell hell n X Y=
      (H ell hell (realCenter n) X (sPole ell hell n)).1*
      (H ell hell (realCenter n) Y (sPole ell hell n)).1/
      (-2*sPole ell hell n*hatB ell hell (realCenter n) (sPole ell hell n)*
        deriv (centeredFamily ell hell n) (sPole ell hell n)) := by
  have he := excitation_eq_hatted ell hell width_pos hf.projector_admitted
    (center_disk_interior n hf.mem_disk) (center_disk_plus_bank n _ hf.mem_disk).2.2.1
    (regularizer_nonzero _ hf.plus_bank) hf.incidence_zero
  rw [selected_hatted_connection ell hell n hf X,selected_hatted_connection ell hell n hf Y]
  simp only [Prod.smul_fst,Prod.fst,smul_eq_mul]
  unfold residueValue
  rw [he]
  unfold hattedExcitation
  change -(hatB ell hell (realCenter n) (sPole ell hell n)/
    (2*sPole ell hell n*deriv (centeredFamily ell hell n) (sPole ell hell n)))*_
    *_=_
  field_simp [hB,hf.frequency_nonzero,hf.simple]
  ring

end RWZ.QNMResidueAllPositions
