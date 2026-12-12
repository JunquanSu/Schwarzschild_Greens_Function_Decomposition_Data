import RWZ.NIAHighFrequencyEndpoint

/-! Bounded model facade. No actual NIA matching remainder is a premise or
conclusion here. The actual removable-bank density is a separate consumer. -/
namespace RWZ.NIAHighFrequency
open Set Filter MeasureTheory
open scoped Topology

theorem model_endpoint_classification (p : Parity) {a X Y : ℝ}
    (ha : 0<a) (hX : X≠0) (hY : Y≠0) :
    (∃ l : ℝ, Tendsto (fun B => ∫ ν in a..B,
      leadingDensity p ν X Y (spatialBudget X Y)) atTop (𝓝 l)) ∧
    ¬ IntegrableOn (fun ν => leadingDensity p ν X Y (spatialBudget X Y)) (Ioi a) :=
  ⟨leading_density_ge_improper p ha le_rfl,
    leading_density_endpoint_nonabsolute p ha hX hY⟩

end RWZ.NIAHighFrequency
