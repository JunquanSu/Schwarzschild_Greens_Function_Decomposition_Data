import RWZ.NonLatticeCutPoleChartsGeometry

namespace RWZ.NonLatticeCutPole.Charts
open Set Filter Metric Complex
open StaticInfinityComplex (clamp clamp_bounds)
open NegativeRadialCharts
open scoped Topology

/-- Actual local uniform generator bound. Clamping permits ALL real times. -/
theorem generator_disk_bound (L : ℝ) (β : ℝ) (upper : Bool) {w : ℂ} {r : ℝ}
    (hball : closedBall w (2*r) ⊆ domain upper) :
    ∃ K : ℝ,0≤K ∧ ∀ Z∈closedBall w (2*r),∀ t : ℝ,‖generator L β upper Z t‖≤K := by
  let S : Set (ℂ×ℝ) := closedBall w (2*r)×ˢIcc 0 1
  have hS : IsCompact S := (isCompact_closedBall w (2*r)).prod (isCompact_Icc : IsCompact (Icc (0:ℝ) 1))
  have hs : S⊆(domain upper)×ˢ(univ:Set ℝ) := fun q hq => ⟨hball hq.1,mem_univ _⟩
  have hc := (generator_joint_continuousOn L β upper).mono hs
  obtain ⟨B,hB⟩ := hS.bddAbove_image hc.norm
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro Z hZ t
  have hb := hB ⟨(Z,clamp t),⟨hZ,clamp_bounds t⟩,rfl⟩
  change ‖generator L β upper Z (clamp t)‖≤B at hb
  rw [generator_clamp] at hb
  exact hb.trans (le_max_right _ _)

end RWZ.NonLatticeCutPole.Charts
