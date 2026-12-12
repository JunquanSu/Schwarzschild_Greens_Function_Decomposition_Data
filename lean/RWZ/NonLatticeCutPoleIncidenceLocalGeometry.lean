import RWZ.NonLatticeCutPoleIncidenceCoordinates

namespace RWZ.NonLatticeCutPole.RealRate
open Set Filter Metric Complex OriginRadialLog
open NonASStripIncidence
open scoped Topology

noncomputable def localBranch (L : ℝ) (β : ℝ) (upper : Bool) : ℂ→ℂ :=
  if upper then upperPrimitive L (nu β) else lowerPrimitive L (nu β)
noncomputable def modelValue (L : ℝ) (β : ℝ) (upper : Bool) (a b r : ℂ) : ℂ :=
  a*originRegularPhysical L (nu β) r+b*basisValue L (nu β) (localBranch L β upper) r
noncomputable def modelFirst (L : ℝ) (β : ℝ) (upper : Bool) (a b r : ℂ) : ℂ :=
  a*originRegularXState L (nu β) r+b*basisFirst L (nu β) (localBranch L β upper) r

theorem actual_local_branch_overlap (L : ℝ) (β : ℝ) {upper : Bool} {r : ℂ}
    (hr : r∈NegativeRadialCharts.domain upper) :
    basisValue L (nu β) (negativePrimitive L (nu β)) r=basisValue L (nu β) (localBranch L β upper) r ∧
    basisFirst L (nu β) (negativePrimitive L (nu β)) r=basisFirst L (nu β) (localBranch L β upper) r := by
  cases upper
  · exact actual_lower_overlap_rows L (nu β) hr
  · exact actual_upper_overlap_rows L (nu β) hr

end RWZ.NonLatticeCutPole.RealRate
