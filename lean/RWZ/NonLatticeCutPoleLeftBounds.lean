import RWZ.NonLatticeCutPoleLeftGeometry
import RWZ.NegativeRadialContinuation

namespace RWZ.NonLatticeCutPole.Left
open Set Filter Metric Complex
open StaticInfinityComplex (clamp clamp_bounds)
open NegativeRadialContinuation
open scoped Topology

/-- Actual local uniform generator bound. Clamping permits ALL real times. -/
theorem generator_disk_bound (L : ℝ) (β : ℝ) {w : ℂ} {r : ℝ}
    (hball : closedBall w (2*r) ⊆ domain) :
    ∃ K : ℝ,0≤K ∧ ∀ Z∈closedBall w (2*r),∀ t : ℝ,‖generator L β Z t‖≤K := by
  let S : Set (ℂ×ℝ) := closedBall w (2*r)×ˢIcc 0 1
  have hS : IsCompact S := (isCompact_closedBall w (2*r)).prod (isCompact_Icc : IsCompact (Icc (0:ℝ) 1))
  have hs : S⊆domain×ˢ(univ:Set ℝ) := fun q hq => ⟨hball hq.1,mem_univ _⟩
  have hc := (generator_joint_continuousOn L β).mono hs
  obtain ⟨B,hB⟩ := hS.bddAbove_image hc.norm
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro Z hZ t
  have hb := hB ⟨(Z,clamp t),⟨hZ,clamp_bounds t⟩,rfl⟩
  change ‖generator L β Z (clamp t)‖≤B at hb
  rw [generator_clamp] at hb
  exact hb.trans (le_max_right _ _)

end RWZ.NonLatticeCutPole.Left
