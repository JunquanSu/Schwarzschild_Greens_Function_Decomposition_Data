import RWZ.PhysicalQNMZerosCutoff

namespace RWZ.PhysicalQNMZeros
open Real Complex Set Filter Metric PhysicalQNM
open scoped Topology

def rootExists (ell : ℕ) (hell : 2≤ell) (n : ℕ) : Prop :=
  ∃s∈closedBall (PhysicalQNM.center n) radius, centeredFamily ell hell n s=0

/-- The actual root is chosen from actual hatted incidence zeros. For the
finitely many unproved low indices the default is the model center; the
eventual theorem, not the definition, discharges actual existence. -/
noncomputable def sPole (ell : ℕ) (hell : 2≤ell) (n : ℕ) : ℂ := by
  classical
  exact if h : rootExists ell hell n then h.choose else PhysicalQNM.center n

theorem sPole_spec (ell : ℕ) (hell : 2≤ell) (n : ℕ)
    (h : rootExists ell hell n) :
    sPole ell hell n∈closedBall (PhysicalQNM.center n) radius ∧
      centeredFamily ell hell n (sPole ell hell n)=0 := by
  simp only [sPole,dif_pos h]
  exact h.choose_spec

theorem selected_eq_of_unique (ell : ℕ) (hell : 2≤ell) (n : ℕ) {z : ℂ}
    (hz : z∈closedBall (PhysicalQNM.center n) radius)
    (hfz : centeredFamily ell hell n z=0)
    (hu : ∀w∈closedBall (PhysicalQNM.center n) radius,
      centeredFamily ell hell n w=0 → w=z) :
    sPole ell hell n=z := by
  have h : rootExists ell hell n := ⟨z,hz,hfz⟩
  have hs := sPole_spec ell hell n h
  exact hu _ hs.1 hs.2

end RWZ.PhysicalQNMZeros
