import RWZ.QNMParityTransferRate
import Mathlib.Analysis.Meromorphic.Basic

namespace RWZ.QNMParityTransfer
open Real Complex Set Filter Metric ExteriorJost PhysicalQNM PhysicalQNMZeros PhysicalQNMExcitation
open scoped Topology

/-- The actual polar Green quotient is meromorphic at the actual root.
Its assigned value at the pole is not used as a finite resolvent limit. -/
theorem selected_z_meromorphic (ell : ℕ) (hell : 2≤ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) (X Y : ℝ) :
    MeromorphicAt (fun s=>ContinuedUP.green .polar ell hell 1 s X Y) (sPole ell hell n) := by
  have hb := (center_disk_plus_bank n _ hf.mem_disk).2.2.1
  have hn := (PhysicalIncidence.H_rows_strict_analytic .polar ell hell (min X Y) 1 hb).1.mul
    (ContinuedUP.value_strict_analytic .polar ell hell (Or.inl rfl) (max X Y) _ hb)
  have hw := PhysicalIncidence.fullW_strict_analytic .polar ell hell (Or.inl rfl) _ hb
  exact hn.meromorphicAt.div hw.meromorphicAt

theorem selected_z_k_residue (ell : ℕ) (hell : 2≤ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) (X Y : ℝ) :
    Tendsto (fun k : ℂ=>(k-kPole ell hell n)*ContinuedUP.green .polar ell hell 1 (-Complex.I*k) X Y)
      (𝓝[≠] (kPole ell hell n)) (𝓝 (Complex.I*zResidue ell hell n X Y)) := by
  exact horizon_residue_s_to_k (fun s=>ContinuedUP.green .polar ell hell 1 s X Y)
    (sPole ell hell n) _ (selected_z_s_residue ell hell n hf X Y)

theorem selected_z_source (ell : ℕ) (hell : 2≤ell) (n : ℕ) {C : ℝ}
    (hf : PhysicalRootFacts ell hell n C) (Y : ℝ) :
    ∀ᶠs : ℂ in 𝓝[≠] (sPole ell hell n),
      derivWithin (fun X=>ContinuedUP.green .polar ell hell 1 s X Y) (Ici Y) Y-
      derivWithin (fun X=>ContinuedUP.green .polar ell hell 1 s X Y) (Iic Y) Y=1 := by
  have hb := (center_disk_plus_bank n _ hf.mem_disk).2.2.1
  have hz := selected_z_root_facts ell hell n hf
  have ht := (PhysicalIncidence.fullW_strict_analytic .polar ell hell (Or.inl rfl) _ hb).differentiableAt.hasDerivAt.tendsto_nhdsNE
    hz.wronskian_simple
  rw [hz.wronskian_zero] at ht
  have he : ∀ᶠw : ℂ in 𝓝[≠] (0:ℂ),w≠0 := self_mem_nhdsWithin
  exact (ht.eventually he).mono (fun s hs=>ContinuedUP.green_source_jump .polar ell hell 1 s hs Y)

/-- Final source/meromorphic/pole transfer, all guards internally derived.
Exact identities hold for ALL real positions, including zero separately
from the nonzero-observer asymptotic rates. -/
theorem actual_z_residue_ready (ell : ℕ) (hell : 2≤ell) :
    ∃N0 : ℕ,∀n : ℕ,N0≤n → ZRootFacts ell hell n ∧∀X Y : ℝ,
      MeromorphicAt (fun s=>ContinuedUP.green .polar ell hell 1 s X Y) (sPole ell hell n) ∧
      Tendsto (fun s : ℂ=>(s-sPole ell hell n)*ContinuedUP.green .polar ell hell 1 s X Y)
        (𝓝[≠] (sPole ell hell n)) (𝓝 (zResidue ell hell n X Y)) ∧
      Tendsto (fun k : ℂ=>(k-kPole ell hell n)*ContinuedUP.green .polar ell hell 1 (-Complex.I*k) X Y)
        (𝓝[≠] (kPole ell hell n)) (𝓝 (Complex.I*zResidue ell hell n X Y)) ∧
      (∀ᶠs : ℂ in 𝓝[≠] (sPole ell hell n),
        derivWithin (fun Z=>ContinuedUP.green .polar ell hell 1 s Z Y) (Ici Y) Y-
        derivWithin (fun Z=>ContinuedUP.green .polar ell hell 1 s Z Y) (Iic Y) Y=1) := by
  obtain ⟨N0,C,_hC,hroot⟩ := actual_physical_qnm_zeros ell hell
  refine ⟨N0,?_⟩
  intro n hn
  have hf := hroot n hn
  exact ⟨selected_z_root_facts ell hell n hf,fun X Y=>⟨selected_z_meromorphic ell hell n hf X Y,
    selected_z_s_residue ell hell n hf X Y,selected_z_k_residue ell hell n hf X Y,selected_z_source ell hell n hf Y⟩⟩

end RWZ.QNMParityTransfer
