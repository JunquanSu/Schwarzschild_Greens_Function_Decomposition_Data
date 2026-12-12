import RWZ.ExteriorMatchingEndpointTransferBank
import RWZ.ExteriorMatchingEndpointTransferUnique
import RWZ.ExteriorMatchingEndpointTransferCAS

/-! MAIN-safe facade. No BesselAffineFramePerturbation or active physical
client is imported. The actual state, ODE, physical bank, whole-disk
endpoint seed and finite-interval uniqueness are all constructed in the
frozen leaves. Horizon/exterior gluing is deliberately outside this API. -/
namespace RWZ.ExteriorMatchingEndpoint
open Set Filter Metric Complex
open scoped Topology

theorem actual_UP_transfer_ready (ell : ℕ) (hell : 2 ≤ ell) (a B : ℝ)
    {R : ℝ} (hR : 0 < R) {s : ℂ} (hs : s ≠ 0) (t : ℝ) :
    fixedCollarPoint R t ∈ exteriorAnalyticDomain ∧
    HasDerivAt (fun u => (transferState ell a R B s u).1)
      (affineBesselSpeed s R*(transferState ell a R B s t).2) t ∧
    HasDerivAt (fun u => (transferState ell a R B s u).2)
      (affineBesselSpeed s R*(1+3/(4*(affineBesselPoint s R t)^2)+affineActualPerturbation ell s R t)*
        (transferState ell a R B s t).1) t := by
  have he := transfer_state_rows ell hell a B hR hs t
  exact ⟨fixed_collar_physical R t hR,he.1,he.2⟩

theorem actual_UP_transfer_seed_ready (ell : ℕ) (hell : 2 ≤ ell)
    {a B : ℝ} (ha : 0 < a) (hB : max ExteriorCollar.farHeight (Real.pi+2) < B) :
    ∃ R0 C : ℝ, 0 < R0 ∧ 0 < C ∧ ∀ (R : ℝ) (s : ℂ),
      R0 ≤ R → ‖s+(R:ℂ)‖ ≤ a →
      ‖(transferState ell a R B s (-Real.sqrt R)).1/Complex.exp (-affineBesselPoint s R (-Real.sqrt R))-1‖ ≤ C/Real.sqrt R ∧
      ‖(transferState ell a R B s (-Real.sqrt R)).2/(-Complex.exp (-affineBesselPoint s R (-Real.sqrt R)))-1‖ ≤ C/Real.sqrt R :=
  transfer_initial_sqrt_error ell hell ha hB

end RWZ.ExteriorMatchingEndpoint
