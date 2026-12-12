import RWZ.CompactSourceParameterAction

/-! Explicit parameter and observer rows for general compact C1 sources. -/
namespace RWZ.CompactSourceParameter
open Set Filter MeasureTheory GreenKernel
open scoped Topology
variable {A : ℝ → ℂ}

noncomputable def parameterSource (f : ℝ×ℝ → ℂ) (P : ℝ×ℝ) : ℂ :=
  fderiv ℝ f P (1,0)

theorem parameterSource_continuous {f : ℝ×ℝ → ℂ} (hf : ContDiff ℝ 1 f) :
    Continuous (parameterSource f) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem parameterSource_compact {f : ℝ×ℝ → ℂ} (hfc : HasCompactSupport f) :
    HasCompactSupport (parameterSource f) := hfc.fderiv_apply ℝ (1,0)

theorem source_parameter_hasDeriv {f : ℝ×ℝ → ℂ} (hf : ContDiff ℝ 1 f) (z Y : ℝ) :
    HasDerivAt (fun w : ℝ => f (w,Y)) (parameterSource f (z,Y)) z :=
  ((hf.differentiable (by norm_num) (z,Y)).hasFDerivAt).comp_hasDerivAt z
    ((hasDerivAt_id z).prodMk (hasDerivAt_const z Y))

/-- The source parameter derivative is an actual integral, with all dominated
conditions derived from continuous compact f and its continuous compact partial. -/
theorem parameter_hasDeriv (H U : ClassicalSolution A) {f : ℝ×ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (z x : ℝ) :
    HasDerivAt (fun w : ℝ => action H U f (w,x))
      (∫ Y : ℝ, radialKernel H U x Y*parameterSource f (z,Y)) z := by
  let F : ℝ×ℝ → ℂ := fun Q => radialKernel H U x Q.1*f (Q.2,Q.1)
  let F' : ℝ×ℝ → ℂ := fun Q => radialKernel H U x Q.1*parameterSource f (Q.2,Q.1)
  have hswap : HasCompactSupport (fun Q : ℝ×ℝ => f (Q.2,Q.1)) :=
    hfc.comp_isClosedEmbedding (Homeomorph.prodComm ℝ ℝ).isClosedEmbedding
  have hswap' : HasCompactSupport (fun Q : ℝ×ℝ => parameterSource f (Q.2,Q.1)) :=
    (parameterSource_compact hfc).comp_isClosedEmbedding (Homeomorph.prodComm ℝ ℝ).isClosedEmbedding
  have hF : Continuous F := by
    exact (((radialKernel_continuous H U).comp
      (continuous_const.prodMk continuous_fst)).mul
      (hf.continuous.comp (continuous_snd.prodMk continuous_fst)))
  have hF' : Continuous F' :=
    (((radialKernel_continuous H U).comp (continuous_const.prodMk continuous_fst)).mul
      ((parameterSource_continuous hf).comp (continuous_snd.prodMk continuous_fst)))
  exact RetardedInverseWeak.compact_integral_hasDeriv F F' hF hswap.mul_left hF' hswap'.mul_left
    (fun Y w => (source_parameter_hasDeriv hf w Y).const_mul (radialKernel H U x Y)) z

theorem parameter_deriv (H U : ClassicalSolution A) {f : ℝ×ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (z x : ℝ) :
    deriv (fun w : ℝ => action H U f (w,x)) z = action H U (parameterSource f) (z,x) :=
  (parameter_hasDeriv H U hf hfc z x).deriv

/-- Existing observation derivative, with one common source cutoff for ALL z. -/
theorem observer_hasDeriv_explicit (H U : ClassicalSolution A) {f : ℝ×ℝ → ℂ}
    (hf : Continuous f) {a b : ℝ}
    (hsupp : ∀ z : ℝ, Function.support (fun Y => f (z,Y)) ⊆ Ioc a b)
    (z x : ℝ) (ha : a<x) (hb : x<b) :
    HasDerivAt (fun t : ℝ => action H U f (z,t))
      (finiteActionFirst H U (fun Y => f (z,Y)) a b x) x :=
  PhysicalCompactInverse.hasDeriv_explicit H U
    (hf.comp (continuous_const.prodMk continuous_id)) (hsupp z) ha hb

theorem observer_deriv_explicit (H U : ClassicalSolution A) {f : ℝ×ℝ → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (x : ℝ) :
    ∃ a b : ℝ, a<x ∧ x<b ∧
      (∀ z : ℝ, Function.support (fun Y => f (z,Y)) ⊆ Ioc a b) ∧
      ∀ z : ℝ, deriv (fun t : ℝ => action H U f (z,t)) x =
        finiteActionFirst H U (fun Y => f (z,Y)) a b x := by
  obtain ⟨a,b,ha,hb,hs⟩ := common_cutoff hfc x
  exact ⟨a,b,ha,hb,hs,fun z => (observer_hasDeriv_explicit H U hf hs z x ha hb).deriv⟩

end RWZ.CompactSourceParameter
#print axioms RWZ.CompactSourceParameter.parameter_hasDeriv
