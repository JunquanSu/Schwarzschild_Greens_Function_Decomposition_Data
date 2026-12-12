import RWZ.ExteriorMatchingEndpointTransferSeedAnalytic

/-! Physical initial-data/client facade. This depends on Beauvoir's
compiled affine frame/unit packet; MAIN integrates it after that packet's
READY seal. The independent UP facade remains TransferReady. -/
namespace RWZ.ExteriorMatchingEndpoint
open Set Filter Metric Complex
open scoped Topology

/-- Actual selected physical initial coordinates: BOTH the uniform
leading coefficient error and whole-disk holomorphy, without a physical
selection/seed premise. Terminal row assembly is MAIN-owned. -/
theorem actual_physical_initial_data_ready (ell : ℕ) (hell : 2 ≤ ell)
    {a B : ℝ} (ha : 0 < a) (hB : max ExteriorCollar.farHeight (Real.pi+2) < B) :
    ∃ R0 C : ℝ, 0 < R0 ∧ 0 < C ∧ ∀ R : ℝ, R0 ≤ R →
      AnalyticOnNhd ℂ (physicalInitialCoordinates ell a R B) (closedBall (-(R:ℂ)) a) ∧
      ∀ s ∈ closedBall (-(R:ℂ)) a,
        ‖physicalInitialCoordinates ell a R B s-(2*Complex.I,-1)‖ ≤ C/Real.sqrt R := by
  obtain ⟨R0,C,hR0,hC,herror⟩ := physical_initial_coordinates_error ell hell ha hB
  refine ⟨max R0 (max (8*(a+1)) (besselAffineFrameDiskCutoff a)),C,
    lt_of_lt_of_le hR0 (le_max_left _ _),hC,?_⟩
  intro R hR
  have h8 : 8*(a+1) ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hf : besselAffineFrameDiskCutoff a ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  refine ⟨physical_initial_coordinates_analytic ell hell ha h8 hf (lt_of_le_of_lt (le_max_left _ _) hB),?_⟩
  intro s hs
  have hn : ‖s+(R:ℂ)‖ ≤ a := by simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hs
  exact herror R s ((le_max_left _ _).trans hR) hn

end RWZ.ExteriorMatchingEndpoint
