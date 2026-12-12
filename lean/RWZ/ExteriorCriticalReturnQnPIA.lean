import RWZ.ExteriorCriticalReturnQn
import RWZ.PIAEndpointConsumerIntegral

/-! New ACTUAL consumers of the frozen conditional PIA five-source packet.
No frozen conditional source is edited. Only the ultraviolet front is used;
no zero-frequency integral is silently included. -/
namespace RWZ.ExteriorCriticalReturn
open Real Complex Set Filter Metric MeasureTheory RightJost
open scoped Topology

theorem pia_endpoint_actual_remainder_rate (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    ∃ ν0 C : ℝ, 0 < ν0 ∧ 0 < C ∧ ∀ ν : ℝ, ν0 ≤ ν →
      ‖piaEndpointRemainder p ell ν X Y‖ ≤ C/(ν*sqrt ν) := by
  obtain ⟨ν0,Cq,_,hCq,hq⟩ := actual_qn_asymptotic p ell hell
  let C := (Cq*piaEndpointUnitBound p ell^2+4*piaEndpointProductError p ell)/2
  have hQ : 0 ≤ potentialMass (physicalPotential p ell) := integral_nonneg (fun t => abs_nonneg _)
  have hCp : 0 ≤ piaEndpointProductError p ell := by
    unfold piaEndpointProductError piaEndpointUnitBound
    positivity
  have hC : 0 < C := by
    have hunit : 0 < piaEndpointUnitBound p ell := Real.exp_pos _
    dsimp [C]
    positivity
  refine ⟨max 1 ν0,C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),hC,?_⟩
  intro ν hν
  exact pia_endpoint_remainder_given_strength p ell hell ((le_max_left _ _).trans hν)
    hX hY hCq.le (hq ν ((le_max_right _ _).trans hν))

theorem pia_endpoint_actual_remainder_integrable (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    ∃ a : ℝ, 0 < a ∧ IntegrableOn (fun ν => piaEndpointRemainder p ell ν X Y) (Ioi a) := by
  obtain ⟨ν0,Cq,_,hCq,hq⟩ := actual_qn_asymptotic p ell hell
  exact ⟨max 1 ν0,lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    pia_endpoint_remainder_integrable_given_strength p ell hell hX hY hCq.le hq⟩

/-- ACTUAL ordinary ultraviolet-front improper integral. The formerly
conditional strength input is discharged by the physical return theorem. -/
theorem pia_endpoint_actual_improper (p : Parity) (ell : ℕ) (hell : 2 ≤ ell)
    {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    ∃ a : ℝ, 0 < a ∧ ∃ l : ℂ, Tendsto (fun B : ℝ =>
      ∫ ν in a..B, piaCutDensity p ell ν X Y (X+Y)) atTop (𝓝 l) := by
  obtain ⟨ν0,Cq,_,hCq,hq⟩ := actual_qn_asymptotic p ell hell
  obtain ⟨l,hl⟩ := pia_endpoint_improper_given_strength p ell hell hX hY hCq.le hq
  exact ⟨max 1 ν0,lt_of_lt_of_le zero_lt_one (le_max_left _ _),l,hl⟩

end RWZ.ExteriorCriticalReturn
