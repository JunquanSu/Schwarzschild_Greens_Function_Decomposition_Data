import RWZ.NIAHighFrequencyPrimitiveBounds
import RWZ.ExteriorCriticalReturnQn

namespace RWZ.NIAHighFrequency
open Real Complex Set Filter MeasureTheory
open scoped Topology

noncomputable def signedCoefficient (p : Parity) (c : Channel) (θ : ℝ) : ℝ :=
  match c with
  | .right => RightJost.piaEndpointParityPhase p*coefficient .right θ
  | .cross => coefficient .cross θ
  | .left => RightJost.piaEndpointParityPhase p*coefficient .left θ

noncomputable def leadingWave (p : Parity) (ν X : ℝ) : ℝ :=
  RightJost.piaEndpointParityPhase p*Real.exp (ν*X)-Real.sin (2*Real.pi*ν)*Real.exp (-ν*X)
noncomputable def leadingDensity (p : Parity) (ν X Y T : ℝ) : ℝ :=
  RightJost.piaEndpointParityPhase p*Real.cos (2*Real.pi*ν)*
    leadingWave p ν X*leadingWave p ν Y*Real.exp (-ν*T)/
      (Real.pi*ν*modelDenominator (2*Real.pi*ν))
noncomputable def spatialBudget (X Y : ℝ) : ℝ := |X|+|Y|

theorem signed_coefficient_bound (p : Parity) (c : Channel) (θ : ℝ) :
    |signedCoefficient p c θ| ≤ 1/Real.pi := by
  cases c
  · rw [signedCoefficient,abs_mul,RightJost.pia_endpoint_parity_phase_abs,one_mul]
    exact coefficient_bound .right θ
  · exact coefficient_bound .cross θ
  · rw [signedCoefficient,abs_mul,RightJost.pia_endpoint_parity_phase_abs,one_mul]
    exact coefficient_bound .left θ

/-- All four physical spatial delays, with the actual RW/Z leading signs.
This is the exact printed model identity, not an assumed actual remainder. -/
theorem leading_density_four_delays (p : Parity) {ν : ℝ} (hν : ν ≠ 0) (X Y T : ℝ) :
    leadingDensity p ν X Y T =
      (signedCoefficient p .right (2*Real.pi*ν)*Real.exp (-ν*(T-X-Y))+
       signedCoefficient p .cross (2*Real.pi*ν)*Real.exp (-ν*(T-X+Y))+
       signedCoefficient p .cross (2*Real.pi*ν)*Real.exp (-ν*(T+X-Y))+
       signedCoefficient p .left (2*Real.pi*ν)*Real.exp (-ν*(T+X+Y)))/ν := by
  have h1 : Real.exp (-ν*(T-X-Y))=Real.exp (-ν*T)*Real.exp (ν*X)*Real.exp (ν*Y) := by
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (-ν*(T-X+Y))=Real.exp (-ν*T)*Real.exp (ν*X)*Real.exp (-ν*Y) := by
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp (-ν*(T+X-Y))=Real.exp (-ν*T)*Real.exp (-ν*X)*Real.exp (ν*Y) := by
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  have h4 : Real.exp (-ν*(T+X+Y))=Real.exp (-ν*T)*Real.exp (-ν*X)*Real.exp (-ν*Y) := by
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  rw [h1,h2,h3,h4]
  have hden : modelDenominator (2*Real.pi*ν) ≠ 0 := (model_denominator_positive _).ne'
  cases p <;> simp only [leadingDensity,leadingWave,signedCoefficient,
    RightJost.piaEndpointParityPhase,coefficient,numerator]
  all_goals generalize hd : modelDenominator (2*Real.pi*ν)=den at *
  all_goals field_simp [hν,Real.pi_ne_zero,hden]
  all_goals ring

theorem four_delays_le_budget (X Y : ℝ) :
    X+Y ≤ spatialBudget X Y ∧ X-Y ≤ spatialBudget X Y ∧
      -X+Y ≤ spatialBudget X Y ∧ -X-Y ≤ spatialBudget X Y := by
  have hx := le_abs_self X
  have hy := le_abs_self Y
  have hxn := neg_abs_le X
  have hyn := neg_abs_le Y
  unfold spatialBudget
  constructor
  · linarith
  constructor
  · linarith
  exact ⟨by linarith,by linarith⟩

theorem maximum_delay (X Y : ℝ) :
    max (X+Y) (max (X-Y) (max (-X+Y) (-X-Y)))=spatialBudget X Y := by
  have hb := four_delays_le_budget X Y
  apply le_antisymm (max_le hb.1 (max_le hb.2.1 (max_le hb.2.2.1 hb.2.2.2)))
  unfold spatialBudget
  by_cases hx : 0 ≤ X
  · rw [abs_of_nonneg hx]
    by_cases hy : 0 ≤ Y
    · rw [abs_of_nonneg hy]
      exact le_max_left _ _
    · rw [abs_of_neg (lt_of_not_ge hy)]
      exact (le_max_left _ _).trans (le_max_right _ _)
  · rw [abs_of_neg (lt_of_not_ge hx)]
    by_cases hy : 0 ≤ Y
    · rw [abs_of_nonneg hy]
      exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    · rw [abs_of_neg (lt_of_not_ge hy)]
      exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

end RWZ.NIAHighFrequency
