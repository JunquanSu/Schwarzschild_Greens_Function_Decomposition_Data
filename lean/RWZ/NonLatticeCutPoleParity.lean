import RWZ.NonLatticeCutPoleBase
import RWZ.ActualBankDarbouxGreen

namespace RWZ.NonLatticeCutPole
open Set Filter Complex ExteriorJost
open scoped Topology

/-- Actual ordinary source W equality on the real NONlattice NIA. Both
limits are justified by genuine closed-bank continuity at a nonresonant
horizon frequency; no physical nonzero-W hypothesis is used. -/
theorem actual_fullW_cut_parity (ell : ℕ) (hell : 2≤ell) {v : ℝ} (hv : 0<v)
    (hn : NonLattice v) {σ : ℝ} (hσ : σ=1 ∨ σ= -1) :
    ContinuedUP.fullW .polar ell hell σ (frequency v)=
      ContinuedUP.fullW .axial ell hell σ (frequency v) := by
  have hs := actual_frequency_nonzero hv
  have hnr := actual_horizon_nonresonant hn
  have hd : 0≤(damping (frequency v) σ).re := by simp [frequency,damping,speed,Complex.mul_re]
  have ht : Tendsto (strictApproach σ (frequency v)) atTop (𝓝[closedRayDamping σ] (frequency v)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨strict_approach_tendsto σ (frequency v),Eventually.of_forall (fun n=>?_)⟩
    exact ContinuedUP.strict_subset_closed σ (strict_approach_mem hσ hd n)
  have hR := (PhysicalIncidence.fullW_closed_continuous_at .axial ell hell hσ hs hd hnr).tendsto.comp ht
  have hZ := (PhysicalIncidence.fullW_closed_continuous_at .polar ell hell hσ hs hd hnr).tendsto.comp ht
  have he : (fun n=>ContinuedUP.fullW .polar ell hell σ (strictApproach σ (frequency v) n))=
      (fun n=>ContinuedUP.fullW .axial ell hell σ (strictApproach σ (frequency v) n)) := by
    funext n
    exact ActualBankDarboux.fullW_parity ell hell hσ (strict_approach_mem hσ hd n)
  change Tendsto (fun n=>ContinuedUP.fullW .polar ell hell σ (strictApproach σ (frequency v) n)) atTop _ at hZ
  rw [he] at hZ
  exact tendsto_nhds_unique hZ hR

end RWZ.NonLatticeCutPole
