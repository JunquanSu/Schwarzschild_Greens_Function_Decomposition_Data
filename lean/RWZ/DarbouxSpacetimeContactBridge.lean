import RWZ.DarbouxSpacetimeContactPairing
import RWZ.CompactSourceParameterDiagonal

/-! Arbitrary-test contact consumer of the separately sealed parameter API.
No tensor density or derivative/integrability premise in physical wrappers. -/
namespace RWZ.DarbouxSpacetimeContact
open Set Filter MeasureTheory GreenKernel PhysicalCompactInverse
open scoped Topology ContDiff

/-- Identify the helper's parameter partial with the derived actual test row. -/
theorem parameterSource_sourceTest {S : ℝ → ℂ} (hS : ContDiff ℝ 1 S)
    {Φ : ℝ×ℝ → ℂ} (hΦ : ContDiff ℝ ∞ Φ) :
    CompactSourceParameter.parameterSource (sourceTest S Φ)=sourceTestX S Φ := by
  funext P
  exact (CompactSourceParameter.source_parameter_hasDeriv (sourceTest_C1 hS hΦ) P.1 P.2).unique
    (sourceTest_hasDeriv hΦ P.1 P.2)

/-- Literal integral linearity turns the cancelled parameter row into B_X B_Y Phi. -/
theorem mixed_diagonal_action {A : ℝ → ℂ} (H U : ClassicalSolution A)
    {S : ℝ → ℂ} (hS : ContDiff ℝ 1 S) {Φ : ℝ×ℝ → ℂ}
    (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ) (z : ℝ) :
    CompactSourceParameter.diagonal H U (mixedTest S Φ) z=
      -CompactSourceParameter.diagonal H U
        (CompactSourceParameter.parameterSource (sourceTest S Φ)) z+
      S z*CompactSourceParameter.diagonal H U (sourceTest S Φ) z := by
  rw [parameterSource_sourceTest hS hΦ]
  have hs := PhysicalCompactInverse.integrable H U
    ((sourceTest_continuous hS.continuous hΦ).comp (continuous_const.prodMk continuous_id))
    (slice_compact (sourceTest_compact S hΦc) z) z
  have hp := PhysicalCompactInverse.integrable H U
    ((sourceTestX_continuous hS.continuous hΦ).comp (continuous_const.prodMk continuous_id))
    (slice_compact (sourceTestX_compact S hΦc) z) z
  change (∫ y, radialKernel H U z y*mixedTest S Φ (z,y))=
    -(∫ y, radialKernel H U z y*sourceTestX S Φ (z,y))+
      S z*(∫ y, radialKernel H U z y*sourceTest S Φ (z,y))
  calc
    _ = ∫ y, -(radialKernel H U z y*sourceTestX S Φ (z,y))+
        S z*(radialKernel H U z y*sourceTest S Φ (z,y)) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun y => by
        dsimp only
        rw [←mixedTest_algebra S Φ (z,y)]
        ring)
    _ = (∫ y, -(radialKernel H U z y*sourceTestX S Φ (z,y)))+
        (∫ y, S z*(radialKernel H U z y*sourceTest S Φ (z,y))) :=
      integral_add (f := fun y => -(radialKernel H U z y*sourceTestX S Φ (z,y)))
        (g := fun y => S z*(radialKernel H U z y*sourceTest S Φ (z,y))) hp.neg (hs.const_mul (S z))
    _ = _ := by rw [integral_neg,integral_const_mul]

/-- Generic implication from an already proved point-source operator contact
for each slice to ALL two-variable tests. Every integration condition is derived. -/
theorem full_pairing {A B : ℝ → ℂ} (H U : ClassicalSolution A) (Z V : ClassicalSolution B)
    (C : ℂ) {S : ℝ → ℂ} (hS : ContDiff ℝ 1 S)
    {Φ : ℝ×ℝ → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ)
    (hpoint : ∀ z, C*CompactSourceParameter.diagonal Z V Φ z=
      deriv (PhysicalCompactInverse.action H U (fun y => sourceTest S Φ (z,y))) z+
        S z*CompactSourceParameter.diagonal H U (sourceTest S Φ) z+Φ (z,z)) :
    Integrable (fun P : ℝ×ℝ => radialKernel Z V P.1 P.2*Φ P) ∧
    Integrable (fun P : ℝ×ℝ => radialKernel H U P.1 P.2*mixedTest S Φ P) ∧
    Integrable (fun X => Φ (X,X)) ∧
    C*(∫ P : ℝ×ℝ, radialKernel Z V P.1 P.2*Φ P)=
      (∫ P : ℝ×ℝ, radialKernel H U P.1 P.2*mixedTest S Φ P)+(∫ X, Φ (X,X)) := by
  have hf := sourceTest_C1 hS hΦ
  have hfc := sourceTest_compact S hΦc
  have hm := mixedTest_continuous hS.continuous hΦ
  have hmc := mixedTest_compact S hΦc
  have hiM : Integrable (CompactSourceParameter.diagonal H U (mixedTest S Φ)) :=
    (CompactSourceParameter.diagonal_continuous H U hm hmc).integrable_of_hasCompactSupport
      (CompactSourceParameter.diagonal_compact H U hmc)
  have he := integrate_contact C S
    (CompactSourceParameter.diagonal H U (sourceTest S Φ))
    (fun z => deriv (PhysicalCompactInverse.action H U (fun y => sourceTest S Φ (z,y))) z)
    (CompactSourceParameter.diagonal H U (CompactSourceParameter.parameterSource (sourceTest S Φ)))
    (CompactSourceParameter.diagonal Z V Φ)
    (CompactSourceParameter.diagonal H U (mixedTest S Φ)) Φ hΦ.continuous hΦc
    (CompactSourceParameter.diagonal_C1 H U hf hfc)
    (CompactSourceParameter.diagonal_compact H U hfc) hiM
    (CompactSourceParameter.diagonal_action_hasDeriv H U hf hfc) hpoint
    (mixed_diagonal_action H U hS hΦ hΦc)
  rw [CompactSourceParameter.diagonal_integral_eq_product Z V hΦ.continuous hΦc,
    CompactSourceParameter.diagonal_integral_eq_product H U hm hmc] at he
  exact ⟨CompactSourceParameter.kernel_source_integrable Z V hΦ.continuous hΦc,
    CompactSourceParameter.kernel_source_integrable H U hm hmc,
    diagonal_integrable hΦ.continuous hΦc,he⟩

end RWZ.DarbouxSpacetimeContact
