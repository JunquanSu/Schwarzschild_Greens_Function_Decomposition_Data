import RWZ.CompactSourceParameterDerivative
import Mathlib.MeasureTheory.Integral.Prod

/-! Diagonal chain rule and the compact/integrable rows needed by the
independent general two-variable contact consumer. No contact algebra here. -/
namespace RWZ.CompactSourceParameter
open Set Filter MeasureTheory GreenKernel
open scoped Topology
variable {A : ℝ → ℂ}

noncomputable def diagonal (H U : ClassicalSolution A) (f : ℝ×ℝ → ℂ) (z : ℝ) : ℂ :=
  action H U f (z,z)

theorem diagonal_continuous (H U : ClassicalSolution A) {f : ℝ×ℝ → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) : Continuous (diagonal H U f) :=
  (action_continuous H U hf hfc).comp (continuous_id.prodMk continuous_id)

theorem diagonal_compact (H U : ClassicalSolution A) {f : ℝ×ℝ → ℂ}
    (hfc : HasCompactSupport f) : HasCompactSupport (diagonal H U f) := by
  apply HasCompactSupport.of_support_subset_isCompact (hfc.isCompact.image continuous_fst)
  intro z hz
  by_contra hn
  have hf0 (Y : ℝ) : f (z,Y)=0 := by
    by_contra hY
    exact hn ⟨(z,Y),subset_tsupport f hY,rfl⟩
  exact hz (by simp only [diagonal,action,hf0,mul_zero,integral_zero])

theorem diagonal_C1 (H U : ClassicalSolution A) {f : ℝ×ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) : ContDiff ℝ 1 (diagonal H U f) :=
  (action_C1 H U hf hfc).comp (contDiff_id.prodMk contDiff_id)

/-- The diagonal derivative contains BOTH observer and source-parameter rows. -/
theorem diagonal_hasDeriv (H U : ClassicalSolution A) {f : ℝ×ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (z : ℝ) :
    HasDerivAt (diagonal H U f)
      (deriv (fun x : ℝ => action H U f (z,x)) z +
        action H U (parameterSource f) (z,z)) z := by
  have hD := ((action_C1 H U hf hfc).differentiable (by norm_num) (z,z)).hasFDerivAt
  let L := fderiv ℝ (action H U f) (z,z)
  have hx : L (0,1) = deriv (fun x : ℝ => action H U f (z,x)) z :=
    (hD.comp_hasDerivAt (f := fun x : ℝ => (z,x)) z ((hasDerivAt_const z z).prodMk (hasDerivAt_id z))).deriv.symm
  have hz : L (1,0) = action H U (parameterSource f) (z,z) :=
    (hD.comp_hasDerivAt (f := fun w : ℝ => (w,z)) z ((hasDerivAt_id z).prodMk (hasDerivAt_const z z))).deriv.symm.trans
      (parameter_deriv H U hf hfc z z)
  have hd := hD.comp_hasDerivAt (f := fun w : ℝ => (w,w)) z ((hasDerivAt_id z).prodMk (hasDerivAt_id z))
  apply hd.congr_deriv
  change L (1,1) = _
  rw [show ((1,1):ℝ×ℝ) = (0,1)+(1,0) by ext <;> norm_num,map_add,hx,hz]

/-- Literal existing-action API requested by the contact consumer. -/
theorem diagonal_action_hasDeriv (H U : ClassicalSolution A) {f : ℝ×ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (z : ℝ) :
    HasDerivAt (fun w : ℝ => PhysicalCompactInverse.action H U (fun Y => f (w,Y)) w)
      (deriv (PhysicalCompactInverse.action H U (fun Y => f (z,Y))) z +
        ∫ Y : ℝ, radialKernel H U z Y*parameterSource f (z,Y)) z :=
  diagonal_hasDeriv H U hf hfc z

theorem parameter_diagonal_continuous (H U : ClassicalSolution A) {f : ℝ×ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    Continuous (diagonal H U (parameterSource f)) :=
  diagonal_continuous H U (parameterSource_continuous hf) (parameterSource_compact hfc)

theorem parameter_diagonal_integrable (H U : ClassicalSolution A) {f : ℝ×ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    Integrable (diagonal H U (parameterSource f)) :=
  (parameter_diagonal_continuous H U hf hfc).integrable_of_hasCompactSupport
    (diagonal_compact H U (parameterSource_compact hfc))

/-- Product absolute integrability, derived from compact support, not a premise. -/
theorem kernel_source_integrable (H U : ClassicalSolution A) {f : ℝ×ℝ → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable (fun P : ℝ×ℝ => radialKernel H U P.1 P.2*f P) :=
  ((radialKernel_continuous H U).mul hf).integrable_of_hasCompactSupport hfc.mul_left

/-- Exact ordinary Fubini dictionary for the diagonal action of a general source. -/
theorem diagonal_integral_eq_product (H U : ClassicalSolution A) {f : ℝ×ℝ → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    (∫ z : ℝ, diagonal H U f z) =
      ∫ P : ℝ×ℝ, radialKernel H U P.1 P.2*f P := by
  have hi := kernel_source_integrable H U hf hfc
  rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
  exact (integral_prod _ hi).symm

/-- The observer row on the diagonal is continuous and absolutely integrable;
these facts follow from the compact diagonal chain rule, not kernel differentiation. -/
theorem observer_diagonal_continuous (H U : ClassicalSolution A) {f : ℝ×ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    Continuous (fun z : ℝ => deriv (fun x : ℝ => action H U f (z,x)) z) := by
  have he : (fun z : ℝ => deriv (fun x : ℝ => action H U f (z,x)) z) =
      (fun z : ℝ => deriv (diagonal H U f) z - diagonal H U (parameterSource f) z) := by
    funext z
    rw [(diagonal_hasDeriv H U hf hfc z).deriv]
    dsimp [diagonal]
    ring
  rw [he]
  exact ((diagonal_C1 H U hf hfc).continuous_deriv (by norm_num)).sub
    (parameter_diagonal_continuous H U hf hfc)

theorem observer_diagonal_compact (H U : ClassicalSolution A) {f : ℝ×ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    HasCompactSupport (fun z : ℝ => deriv (fun x : ℝ => action H U f (z,x)) z) := by
  have hc := (diagonal_compact H U hfc).deriv.add
    (diagonal_compact H U (parameterSource_compact hfc)).neg'
  have he : (fun z : ℝ => deriv (fun x : ℝ => action H U f (z,x)) z) =
      (fun z : ℝ => deriv (diagonal H U f) z + -diagonal H U (parameterSource f) z) := by
    funext z
    rw [(diagonal_hasDeriv H U hf hfc z).deriv]
    dsimp [diagonal]
    ring
  rw [he]
  exact hc

theorem observer_diagonal_integrable (H U : ClassicalSolution A) {f : ℝ×ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    Integrable (fun z : ℝ => deriv (fun x : ℝ => action H U f (z,x)) z) :=
  (observer_diagonal_continuous H U hf hfc).integrable_of_hasCompactSupport
    (observer_diagonal_compact H U hf hfc)

end RWZ.CompactSourceParameter
#print axioms RWZ.CompactSourceParameter.diagonal_action_hasDeriv
